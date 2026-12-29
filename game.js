(() => {
  'use strict';
  const boardEl = document.getElementById('board');
  const symbols = {K:'♔',Q:'♕',R:'♖',B:'♗',N:'♘',P:'♙',k:'♚',q:'♛',r:'♜',b:'♝',n:'♞',p:'♟'};
  const names = {K:'King',Q:'Queen',R:'Rook',B:'Bishop',N:'Knight',P:'Pawn',k:'King',q:'Queen',r:'Rook',b:'Bishop',n:'Knight',p:'Pawn'};
  const promoChoices = ['Q','R','B','N'];
  let state, selected = null, legalTargets = [], flipped = false, history = [], pendingPromotion = null, soundOn = true, toastTimer;
  const initialBoard = () => [
    'rnbqkbnr'.split(''), 'pppppppp'.split(''), Array(8).fill(null), Array(8).fill(null),
    Array(8).fill(null), Array(8).fill(null), 'PPPPPPPP'.split(''), 'RNBQKBNR'.split('')
  ].flat();
  const freshState = () => ({board:initialBoard(),turn:'w',rights:{K:true,Q:true,k:true,q:true},ep:null,halfmove:0,fullmove:1,moves:[],captured:{w:[],b:[]},winner:null,explodedKing:null,lastMove:null});
  const copy = value => JSON.parse(JSON.stringify(value));
  const file = i => String.fromCharCode(97 + i % 8);
  const rank = i => 8 - Math.floor(i / 8);
  const coord = i => `${file(i)}${rank(i)}`;
  const colorOf = p => p && (p === p.toUpperCase() ? 'w':'b');
  const inside = (r,c) => r>=0 && r<8 && c>=0 && c<8;
  const index = (r,c) => r*8+c;

  function attacked(board, square, byColor) {
    const r=Math.floor(square/8), c=square%8;
    const pawnRow = r + (byColor==='w'?1:-1);
    for (const dc of [-1,1]) if (inside(pawnRow,c+dc)) {
      const p=board[index(pawnRow,c+dc)]; if(p && colorOf(p)===byColor && p.toLowerCase()==='p') return true;
    }
    for (const [dr,dc] of [[-2,-1],[-2,1],[-1,-2],[-1,2],[1,-2],[1,2],[2,-1],[2,1]]) {
      if(!inside(r+dr,c+dc)) continue; const p=board[index(r+dr,c+dc)];
      if(p && colorOf(p)===byColor && p.toLowerCase()==='n') return true;
    }
    for(const [dr,dc] of [[-1,-1],[-1,0],[-1,1],[0,-1],[0,1],[1,-1],[1,0],[1,1]]){
      let nr=r+dr,nc=c+dc,distance=1;
      while(inside(nr,nc)){const p=board[index(nr,nc)];if(p){if(colorOf(p)===byColor){const kind=p.toLowerCase();if(kind==='k'&&distance===1)return true;if(kind==='q'||(dr===0||dc===0?kind==='r':kind==='b'))return true;}break;}nr+=dr;nc+=dc;distance++;}
    }
    return false;
  }
  function kingSquare(board,color){return board.findIndex(p=>p===(color==='w'?'K':'k'));}
  function inCheck(board,color){const k=kingSquare(board,color);return k<0||attacked(board,k,color==='w'?'b':'w');}

  function pseudoMoves(from, board=state.board, rights=state.rights, ep=state.ep){
    const piece=board[from]; if(!piece)return [];
    const color=colorOf(piece),kind=piece.toLowerCase(),r=Math.floor(from/8),c=from%8,out=[];
    const push=(nr,nc,extra={})=>{if(inside(nr,nc)){const to=index(nr,nc),target=board[to];if(!target||colorOf(target)!==color)out.push({from,to,...extra});}};
    if(kind==='p'){
      const dir=color==='w'?-1:1,start=color==='w'?6:1,last=color==='w'?0:7,nr=r+dir;
      if(inside(nr,c)&&!board[index(nr,c)]){push(nr,c,nr===last?{promote:true}:{});if(r===start&&!board[index(r+2*dir,c)])push(r+2*dir,c,{double:true});}
      for(const dc of [-1,1])if(inside(nr,c+dc)){const to=index(nr,c+dc),target=board[to];if(target&&colorOf(target)!==color)push(nr,c+dc,nr===last?{promote:true}:{});else if(to===ep)out.push({from,to,epCapture:index(r,c+dc)});}
    } else if(kind==='n'){
      for(const [dr,dc] of [[-2,-1],[-2,1],[-1,-2],[-1,2],[1,-2],[1,2],[2,-1],[2,1]])push(r+dr,c+dc);
    } else if(kind==='k'){
      for(let dr=-1;dr<=1;dr++)for(let dc=-1;dc<=1;dc++)if(dr||dc)push(r+dr,c+dc);
      if(color==='w'&&from===60&&!inCheck(board,color)){
        if(rights.K&&board[61]===null&&board[62]===null&&board[63]==='R'&&!attacked(board,61,'b')&&!attacked(board,62,'b'))out.push({from,to:62,castle:'K'});
        if(rights.Q&&board[59]===null&&board[58]===null&&board[57]===null&&board[56]==='R'&&!attacked(board,59,'b')&&!attacked(board,58,'b'))out.push({from,to:58,castle:'Q'});
      }
      if(color==='b'&&from===4&&!inCheck(board,color)){
        if(rights.k&&board[5]===null&&board[6]===null&&board[7]==='r'&&!attacked(board,5,'w')&&!attacked(board,6,'w'))out.push({from,to:6,castle:'k'});
        if(rights.q&&board[3]===null&&board[2]===null&&board[1]===null&&board[0]==='r'&&!attacked(board,3,'w')&&!attacked(board,2,'w'))out.push({from,to:2,castle:'q'});
      }
    }else{
      const dirs=[];if(kind==='b'||kind==='q')dirs.push([-1,-1],[-1,1],[1,-1],[1,1]);if(kind==='r'||kind==='q')dirs.push([-1,0],[1,0],[0,-1],[0,1]);
      for(const [dr,dc] of dirs){let nr=r+dr,nc=c+dc;while(inside(nr,nc)){const to=index(nr,nc),target=board[to];if(!target)out.push({from,to});else{if(colorOf(target)!==color)out.push({from,to});break;}nr+=dr;nc+=dc;}}
    }
    return out;
  }
  function applyToBoard(board,move){
    const b=board.slice(),piece=b[move.from];b[move.from]=null;
    if(move.epCapture!==undefined)b[move.epCapture]=null;
    b[move.to]=move.promotion?(colorOf(piece)==='w'?move.promotion:move.promotion.toLowerCase()):piece;
    if(move.castle){if(move.castle==='K'){b[63]=null;b[61]='R';}if(move.castle==='Q'){b[56]=null;b[59]='R';}if(move.castle==='k'){b[7]=null;b[5]='r';}if(move.castle==='q'){b[0]=null;b[3]='r';}}
    return b;
  }
  function legalMoves(from){return pseudoMoves(from).filter(move=>!inCheck(applyToBoard(state.board,move),state.turn));}
  function allLegal(color){const turn=state.turn;state.turn=color;let result=[];for(let i=0;i<64;i++)if(colorOf(state.board[i])===color)result.push(...legalMoves(i));state.turn=turn;return result;}
  function algebraic(move,piece,captured){
    if(move.castle)return move.castle.toLowerCase()==='k'?'O-O':'O-O-O';
    const kind=piece.toLowerCase()==='p'?'':piece.toUpperCase();
    return `${kind}${captured||move.epCapture!==undefined?'×':'·'}${coord(move.to)}${move.promotion?`=${move.promotion}`:''}`;
  }

  function render(){
    boardEl.innerHTML='';const rows=flipped?[7,6,5,4,3,2,1,0]:[0,1,2,3,4,5,6,7],cols=flipped?[7,6,5,4,3,2,1,0]:[0,1,2,3,4,5,6,7];
    const checkedKing=state.winner?null:inCheck(state.board,state.turn)?kingSquare(state.board,state.turn):-1;
    rows.forEach(r=>cols.forEach(c=>{
      const sq=index(r,c),piece=state.board[sq],btn=document.createElement('button');
      btn.type='button';btn.className=`square ${(r+c)%2?'dark':'light'}`;btn.dataset.square=sq;btn.setAttribute('role','gridcell');
      const target=legalTargets.find(m=>m.to===sq);
      if(selected===sq)btn.classList.add('selected');if(target)btn.classList.add(state.board[sq]||target.epCapture!==undefined?'legal-capture':'legal-empty');
      if(state.lastMove&&(state.lastMove.from===sq||state.lastMove.to===sq))btn.classList.add('last-move');if(sq===checkedKing)btn.classList.add('in-check');
      const label=`${coord(sq)}${piece?`, ${colorOf(piece)==='w'?'white':'black'} ${names[piece]}`:''}${selected===sq?', selected':''}${target?', legal move':''}`;btn.setAttribute('aria-label',label);
      if(piece){const span=document.createElement('span');span.className=`piece ${colorOf(piece)==='w'?'white-piece':'black-piece'}`;span.textContent=symbols[piece];if(state.explodedKing===sq)span.classList.add('explode');if(state.lastMove?.to===sq&&!state.winner)span.classList.add('move-piece');btn.append(span);}
      if((!flipped&&c===0)||(flipped&&c===7)){const a=document.createElement('span');a.className='coord';a.textContent=String(8-r);btn.append(a);}
      btn.addEventListener('click',onSquareClick);boardEl.append(btn);
    }));
    document.getElementById('rankLabels').innerHTML=rows.map(r=>`<span>${8-r}</span>`).join('');document.getElementById('fileLabels').innerHTML=cols.map(c=>`<span>${String.fromCharCode(97+c)}</span>`).join('');
    document.getElementById('whiteTurn').classList.toggle('active',state.turn==='w'&&!state.winner);document.getElementById('blackTurn').classList.toggle('active',state.turn==='b'&&!state.winner);
    document.getElementById('whiteCaptured').textContent=state.captured.w.map(p=>symbols[p]).join('');document.getElementById('blackCaptured').textContent=state.captured.b.map(p=>symbols[p]).join('');
    renderStatus();renderLog();document.getElementById('undoButton').disabled=history.length===0;
  }
  function renderStatus(){
    const card=document.getElementById('statusCard'),label=document.getElementById('statusLabel'),text=document.getElementById('statusText'),detail=document.getElementById('statusDetail'),orb=document.querySelector('#statusOrb span');
    card.classList.toggle('victory',!!state.winner);
    if(state.winner==='draw'){label.textContent='A RARE STALEMATE';text.textContent='A draw';detail.textContent='Neither side can make a legal move.';orb.textContent='✧';}
    else if(state.winner){label.textContent='KING DETONATED';text.textContent=`${state.winner==='w'?'White':'Black'} wins!`;detail.textContent='One check. One spectacular finish.';orb.textContent='✹';}
    else{label.textContent=inCheck(state.board,state.turn)?'KING IN DANGER':(state.turn==='w'?'YOUR MOVE':'RIVAL’S MOVE');text.textContent=`${state.turn==='w'?'White':'Black'} to move`;detail.textContent=inCheck(state.board,state.turn)?'Find a safe move — or lose your king.':(state.turn==='w'?'Choose a piece to begin.':'The rival is plotting…');orb.textContent=state.turn==='w'?'♙':'♟';}
  }
  function renderLog(){
    const log=document.getElementById('moveLog');document.getElementById('moveCount').textContent=`${state.moves.length} ${state.moves.length===1?'MOVE':'MOVES'}`;
    if(!state.moves.length){log.innerHTML='<div class="empty-log"><span>♜</span><br>Your first move will be<br>written into legend.</div>';return;}
    log.innerHTML='';for(let i=0;i<state.moves.length;i+=2){const row=document.createElement('div');row.className='move-row';row.innerHTML=`<span class="move-number">${String(i/2+1).padStart(2,'0')}</span><span class="move-entry">${state.moves[i]?.notation||''}</span><span class="move-entry">${state.moves[i+1]?.notation||''}</span>`;log.append(row);}log.scrollTop=log.scrollHeight;
  }
  function onSquareClick(event){
    if(state.winner||pendingPromotion)return;const sq=Number(event.currentTarget.dataset.square),piece=state.board[sq],target=legalTargets.find(m=>m.to===sq);
    if(selected!==null&&target){if(target.promote){showPromotion(target);return;}makeMove(target);return;}
    if(piece&&colorOf(piece)===state.turn){selected=sq;legalTargets=legalMoves(sq);render();return;}
    if(selected!==null){selected=null;legalTargets=[];render();}
  }
  function showPromotion(move){
    pendingPromotion=move;const wrap=document.getElementById('promotionOptions');wrap.innerHTML='';const color=state.turn;
    promoChoices.forEach(kind=>{const btn=document.createElement('button');btn.className='promotion-choice';btn.type='button';btn.textContent=symbols[color==='w'?kind:kind.toLowerCase()];btn.setAttribute('aria-label',`Promote to ${names[kind]}`);btn.addEventListener('click',()=>{document.getElementById('promotionBackdrop').hidden=true;const chosen={...pendingPromotion,promotion:kind};pendingPromotion=null;makeMove(chosen);});wrap.append(btn);});
    document.getElementById('promotionBackdrop').hidden=false;wrap.querySelector('button').focus();
  }
  function makeMove(move){
    history.push(copy(state));const board=state.board,piece=board[move.from],taken=move.epCapture!==undefined?board[move.epCapture]:board[move.to];
    let notation=algebraic(move,piece,taken);if(taken)state.captured[state.turn].push(taken);
    state.board=applyToBoard(board,move);state.lastMove={from:move.from,to:move.to};
    if(piece.toLowerCase()==='k'){if(state.turn==='w'){state.rights.K=false;state.rights.Q=false;}else{state.rights.k=false;state.rights.q=false;}}
    if(piece==='R'&&move.from===63)state.rights.K=false;if(piece==='R'&&move.from===56)state.rights.Q=false;if(piece==='r'&&move.from===7)state.rights.k=false;if(piece==='r'&&move.from===0)state.rights.q=false;
    if(taken==='R'&&move.to===63)state.rights.K=false;if(taken==='R'&&move.to===56)state.rights.Q=false;if(taken==='r'&&move.to===7)state.rights.k=false;if(taken==='r'&&move.to===0)state.rights.q=false;
    state.ep=move.double?(move.from+move.to)/2:null;state.halfmove=piece.toLowerCase()==='p'||taken?0:state.halfmove+1;
    const mover=state.turn,opponent=mover==='w'?'b':'w';state.turn=opponent;if(mover==='b')state.fullmove++;
    const checking=inCheck(state.board,opponent);
    if(checking){const king=kingSquare(state.board,opponent);state.winner=mover;state.explodedKing=king;notation+=' check & detonation!';}
    else if(allLegal(opponent).length===0){state.winner='draw';notation+=' stalemate';}
    state.moves.push({color:mover,notation});selected=null;legalTargets=[];render();playSound(state.winner&&state.winner!=='draw'?'boom':(taken?'capture':'move'));
    if(state.winner&&state.winner!=='draw'){
      setTimeout(()=>{if(state.explodedKing!==null){state.board[state.explodedKing]=null;state.explodedKing=null;render();}},620);
    }
  }
  function playSound(kind){
    if(!soundOn)return;try{const Ctx=window.AudioContext||window.webkitAudioContext;if(!Ctx)return;const ctx=new Ctx(),now=ctx.currentTime;
      const notes=kind==='boom'?[110,82,55]:kind==='capture'?[340,220]:[kind==='move'?520:280];
      notes.forEach((freq,i)=>{const osc=ctx.createOscillator(),gain=ctx.createGain();osc.type=kind==='boom'?'sawtooth':'sine';osc.frequency.setValueAtTime(freq,now+i*.065);if(kind==='boom')osc.frequency.exponentialRampToValueAtTime(Math.max(35,freq*.35),now+.38+i*.065);gain.gain.setValueAtTime(.0001,now+i*.065);gain.gain.exponentialRampToValueAtTime(kind==='boom'?.12:.035,now+.012+i*.065);gain.gain.exponentialRampToValueAtTime(.0001,now+(kind==='boom'?.52:.16)+i*.065);osc.connect(gain);gain.connect(ctx.destination);osc.start(now+i*.065);osc.stop(now+(kind==='boom'?.55:.2)+i*.065);});setTimeout(()=>ctx.close(),800);
    }catch(_){/* Audio is an optional flourish; the board remains playable. */}
  }
  function showToast(message){const toast=document.getElementById('toast');toast.textContent=message;toast.classList.add('show');clearTimeout(toastTimer);toastTimer=setTimeout(()=>toast.classList.remove('show'),1700);}
  document.getElementById('newGameButton').addEventListener('click',()=>{state=freshState();history=[];selected=null;legalTargets=[];pendingPromotion=null;document.getElementById('promotionBackdrop').hidden=true;render();showToast('A fresh duel begins. Good luck.');});
  document.getElementById('flipButton').addEventListener('click',()=>{flipped=!flipped;render();});
  document.getElementById('undoButton').addEventListener('click',()=>{if(!history.length)return;state=history.pop();selected=null;legalTargets=[];document.getElementById('promotionBackdrop').hidden=true;pendingPromotion=null;render();showToast('Your last move has been undone.');});
  document.getElementById('soundToggle').addEventListener('click',event=>{soundOn=!soundOn;event.currentTarget.innerHTML=`♫ <span>Sound ${soundOn?'on':'off'}</span>`;event.currentTarget.setAttribute('aria-label',`Turn sound ${soundOn?'off':'on'}`);});
  document.getElementById('promotionBackdrop').addEventListener('click',event=>{if(event.target.id==='promotionBackdrop'){event.currentTarget.hidden=true;pendingPromotion=null;}});
  document.addEventListener('keydown',event=>{if(event.key==='Escape'&&!document.getElementById('promotionBackdrop').hidden){document.getElementById('promotionBackdrop').hidden=true;pendingPromotion=null;}});
  state=freshState();render();
})();
