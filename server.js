'use strict';
// Jin-Rou online. Servidor do jogo, sem dependências externas.
// Rodar: node server.js  (a porta vem de PORT ou usa 3000)
const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');

const PORT = process.env.PORT || 3000;
const SCALE = Number(process.env.TIME_SCALE) || 1; // só para testes automáticos
const PAGE = fs.readFileSync(path.join(__dirname, 'index.html'));

const MIN_PLAYERS = 4, MAX_PLAYERS = 20, MAX_ROOMS = 500;
const NIGHT_ORDER = ['guarda', 'lobo', 'vidente', 'necromante'];
const SPECIALS = ['vidente', 'guarda', 'necromante', 'traidor'];
const ROLE_NAME = { lobo: 'Lobisomem', cidadao: 'Cidadão', vidente: 'Vidente', guarda: 'Guarda-costas', necromante: 'Necromante', traidor: 'Traidor' };
const T = { fall: 7500, actMin: 13000, afterPick: 2500, afterInfo: 6000, ghostExtra: 10000, close: 5000, dawn: 9000, voteEnd: 1200, result: 10000 };
const DEFAULTS = { discussion: 180, action: 45, vote: 60, first: 'noite', audio: 'todos' };
const ALLOWED = { discussion: [60, 120, 180, 300, 420, 600], action: [30, 45, 60, 90], vote: [30, 60, 90], first: ['noite', 'dia'], audio: ['todos', 'anfitriao'] };

const rooms = new Map();
const pick = a => a[crypto.randomInt(a.length)];
const shuffle = a => { a = a.slice(); for (let i = a.length - 1; i > 0; i--) { const j = crypto.randomInt(i + 1); [a[i], a[j]] = [a[j], a[i]]; } return a; };
class GameError extends Error {}
const fail = m => { throw new GameError(m); };

/* ---------- Salas e jogadores ---------- */
function newRoom() {
  if (rooms.size >= MAX_ROOMS) fail('O servidor está cheio. Tente de novo mais tarde.');
  let code;
  do { code = Array.from({ length: 4 }, () => pick('ABCDEFGHJKLMNPRSTUVXZ'.split(''))).join(''); } while (rooms.has(code));
  const r = { code, players: [], hostId: null, settings: { ...DEFAULTS }, custom: null, phase: 'lobby', cue: null, cueN: 0, timer: null, paused: false, seenAt: Date.now(), game: 0 };
  resetGame(r);
  rooms.set(code, r);
  return r;
}
function resetGame(r) {
  clearTimer(r);
  Object.assign(r, { paused: false, day: 0, night: 0, step: null, picks: new Map(), votes: new Map(), candidates: null, runoff: false, result: null, dawn: null, winner: null, victim: null, guarded: null, lastBanished: null, history: [], clock: null });
}
function cleanName(s) { return String(s || '').replace(/[\u0000-\u001f\u007f<>\u200b-\u200f\u202a-\u202e]/g, '').replace(/\s+/g, ' ').trim().slice(0, 14).trim(); }
function addPlayer(r, rawName, bot) {
  const name = cleanName(rawName);
  if (!name) fail('Escreva seu nome para entrar.');
  if (r.players.length >= MAX_PLAYERS) fail('Esta sala já tem ' + MAX_PLAYERS + ' jogadores.');
  if (r.players.some(p => p.name.toLowerCase() === name.toLowerCase())) fail('Já existe alguém com esse nome na sala. Use outro.');
  const p = { id: crypto.randomBytes(4).toString('hex'), token: crypto.randomBytes(18).toString('hex'), name, bot: !!bot, conns: new Set(), playing: false, alive: false, role: null, ready: false, notes: [], lastProtected: null, offSince: Date.now() };
  r.players.push(p);
  if (!r.hostId && !bot) r.hostId = p.id;
  return p;
}
const byId = (r, id) => r.players.find(p => p.id === id);
const inGame = r => r.players.filter(p => p.playing);
const alive = r => r.players.filter(p => p.playing && p.alive);
const aliveRole = (r, role) => alive(r).filter(p => p.role === role);
const nameOf = (r, id) => (byId(r, id) || { name: '?' }).name;
function newHost(r) {
  const h = r.players.find(p => !p.bot && p.conns.size) || r.players.find(p => !p.bot);
  r.hostId = h ? h.id : null;
}

/* ---------- Composição ---------- */
function autoComp(n) {
  const c = { lobo: 1, vidente: 1, guarda: 0, necromante: 0, traidor: 0 };
  if (n >= 6) { c.lobo = 2; c.guarda = 1; }
  if (n >= 8) c.traidor = 1;
  if (n >= 9) c.necromante = 1;
  if (n >= 12) c.lobo = 3;
  if (n >= 17) c.lobo = 4;
  return c;
}
function comp(r, n = r.players.length) {
  const c = { ...(r.custom || autoComp(n)) };
  c.cidadao = n - c.lobo - SPECIALS.reduce((s, k) => s + c[k], 0);
  return c;
}
function startProblem(r) {
  const n = r.players.length;
  if (n < MIN_PLAYERS) return n === MIN_PLAYERS - 1 ? 'Falta 1 jogador para começar.' : `Faltam ${MIN_PLAYERS - n} jogadores para começar.`;
  const c = comp(r);
  if (c.cidadao < 0) return 'Há mais cartas do que jogadores. Tire alguma carta especial.';
  if (c.lobo * 2 >= n) return 'Há lobisomens demais para este número de jogadores.';
  return null;
}

/* ---------- Relógio ---------- */
function clearTimer(r) { if (r.timer) { clearTimeout(r.timer.h); r.timer = null; } }
function arm(r, ms, fn, raw) {
  clearTimer(r);
  if (!raw) ms *= SCALE;
  const t = { fn, end: Date.now() + ms, h: null, left: ms };
  r.timer = t;
  if (!r.paused) t.h = setTimeout(() => fire(r, t), ms);
}
function fire(r, t) {
  if (r.timer !== t) return;
  r.timer = null;
  try { t.fn(); } catch (e) { console.error('Erro no relógio da sala', r.code, e); }
}
// Relógio visível. É separado do timer interno para não revelar se um papel já agiu.
function showClock(r, ms) { ms *= SCALE; r.clock = { end: Date.now() + ms, total: ms }; }
function pause(r) {
  if (r.paused || !r.timer) return;
  r.paused = true; r.pausedAt = Date.now();
  clearTimeout(r.timer.h);
  r.timer.left = Math.max(0, r.timer.end - r.pausedAt);
}
function resume(r) {
  if (!r.paused) return;
  const d = Date.now() - r.pausedAt;
  r.paused = false;
  if (r.clock) r.clock.end += d;
  if (r.step) r.step.minEnd += d;
  const t = r.timer;
  if (t) { t.end += d; t.h = setTimeout(() => fire(r, t), t.left); }
}
function cue(r, key, text) { r.cue = { id: r.game + '-' + (++r.cueN), key, text, at: Date.now() }; }

/* ---------- Andamento da partida ---------- */
function startGame(r) {
  const problem = startProblem(r);
  if (problem) fail(problem);
  resetGame(r);
  r.game++;
  r.comp = comp(r);
  const deck = [];
  for (const [role, n] of Object.entries(r.comp)) for (let i = 0; i < n; i++) deck.push(role);
  const cards = shuffle(deck);
  r.players.forEach((p, i) => Object.assign(p, { role: cards[i], playing: true, alive: true, ready: p.bot, notes: [], lastProtected: null }));
  r.phase = 'cartas';
  cue(r, 'cartas', 'As cartas foram sorteadas. Veja a sua em segredo.');
}
function maybeLeaveCards(r) { if (r.phase === 'cartas' && alive(r).every(p => p.ready)) begin(r); }
function begin(r) { r.settings.first === 'dia' ? startDay(r, true) : startNight(r); }

function startNight(r) {
  r.phase = 'noite'; r.night++;
  Object.assign(r, { victim: null, guarded: null, result: null, dawn: null, step: null, clock: null });
  r.picks.clear();
  cue(r, 'noite', 'A noite chegou. Todos fechem os olhos.');
  const queue = NIGHT_ORDER.filter(k => r.comp[k] > 0);
  const next = () => {
    const role = queue.shift();
    if (!role) return startDawn(r);
    openStep(r, role, next);
  };
  arm(r, T.fall, next);
  push(r);
}
function openStep(r, role, next) {
  const many = role === 'lobo' && r.comp.lobo > 1;
  const act = r.settings.action * 1000;
  r.picks.clear();
  r.step = { role, sub: 'agir', minEnd: Date.now() + T.actMin * SCALE, done: false, next, info: null };
  showClock(r, act);
  const text = {
    guarda: 'Guarda-costas, acorde. Escolha quem você vai proteger.',
    lobo: many ? 'Lobisomens, acordem. Escolham juntos uma vítima.' : 'Lobisomem, acorde. Escolha uma vítima.',
    vidente: 'Vidente, acorde. Escolha quem você quer investigar.',
    necromante: 'Necromante, acorde. Veja quem era a última pessoa banida.'
  }[role];
  cue(r, role, text);
  const actors = aliveRole(r, role);
  if (role === 'necromante') for (const p of actors) {
    const b = r.lastBanished;
    if (b && !p.notes.some(n => n.id === b.id)) p.notes.push({ id: b.id, name: b.name, wolf: b.wolf });
  }
  // Papel já eliminado: a chamada continua acontecendo, com espera variável, para não entregar nada.
  if (!actors.length) arm(r, T.actMin + crypto.randomInt(T.ghostExtra), () => closeStep(r));
  else arm(r, act, () => closeStep(r));
  push(r);
  botsAct(r);
}
function stepDone(r, wait) {
  if (r.step.done) return;
  r.step.done = true;
  arm(r, Math.max(r.step.minEnd - Date.now(), wait * SCALE), () => closeStep(r), true);
}
function closeStep(r) {
  const s = r.step, role = s.role;
  if (role === 'lobo') {
    const tally = new Map();
    for (const [w, t] of r.picks) if (byId(r, w)?.alive && byId(r, t)?.alive) tally.set(t, (tally.get(t) || 0) + 1);
    if (tally.size) { const top = Math.max(...tally.values()); r.victim = pick([...tally].filter(e => e[1] === top).map(e => e[0])); }
  }
  if (role === 'guarda') for (const p of aliveRole(r, 'guarda')) {
    const t = r.picks.get(p.id) || null;
    p.lastProtected = t; r.guarded = t;
  }
  s.sub = 'fechar'; r.clock = null;
  const many = role === 'lobo' && r.comp.lobo > 1;
  cue(r, 'fechar', many ? 'Lobisomens, fechem os olhos.' : ROLE_NAME[role] + ', feche os olhos.');
  arm(r, T.close, s.next);
  push(r);
}
function nightAct(r, p, target) {
  const s = r.step;
  if (r.phase !== 'noite' || !s || s.sub !== 'agir' || p.role !== s.role || !p.alive) fail('Não é a sua vez agora.');
  if (s.done) return; // outro lobo fechou a escolha no mesmo instante
  if (s.role === 'necromante') return stepDone(r, T.afterPick);
  if (!targetsFor(r, p).includes(target)) fail('Você não pode escolher essa pessoa.');
  if (s.role === 'vidente' && r.picks.has(p.id)) fail('Você já investigou alguém nesta noite.');
  r.picks.set(p.id, target);
  if (s.role === 'vidente') {
    const t = byId(r, target), wolf = t.role === 'lobo';
    s.info = { name: t.name, wolf };
    p.notes.push({ id: t.id, name: t.name, wolf });
    r.history.push({ when: `Noite ${r.night}`, text: `${p.name} (Vidente) investigou ${t.name}: ${wolf ? 'lobisomem' : 'humano'}.` });
    return stepDone(r, T.afterInfo);
  }
  if (s.role === 'guarda') return stepDone(r, T.afterPick);
  if (!p.bot) for (const b of aliveRole(r, 'lobo')) if (b.bot) r.picks.set(b.id, target);
  checkPack(r);
}
function checkPack(r) {
  const pack = aliveRole(r, 'lobo');
  if (pack.length && pack.every(w => r.picks.has(w.id)) && new Set(pack.map(w => r.picks.get(w.id))).size === 1) stepDone(r, T.afterPick);
}
function targetsFor(r, p) {
  const others = alive(r).filter(x => x.id !== p.id);
  if (r.phase === 'voto') return others.filter(x => !r.candidates || r.candidates.includes(x.id)).map(x => x.id);
  if (r.phase !== 'noite' || !r.step || r.step.role !== p.role) return [];
  if (p.role === 'lobo') return others.filter(x => x.role !== 'lobo').map(x => x.id);
  if (p.role === 'guarda') return others.filter(x => x.id !== p.lastProtected).map(x => x.id);
  if (p.role === 'vidente') return others.map(x => x.id);
  return [];
}

function startDawn(r) {
  r.phase = 'amanhecer'; r.step = null; r.clock = null; r.day++;
  const v = r.victim && byId(r, r.victim);
  const attacked = v && v.alive;
  const saved = attacked && r.guarded === v.id;
  const when = `Noite ${r.night}`;
  if (r.guarded) r.history.push({ when, text: `O Guarda-costas protegeu ${nameOf(r, r.guarded)}.` });
  if (attacked) {
    r.history.push({ when, text: `Os lobos atacaram ${v.name}${saved ? ', que estava sob proteção' : ''}.` });
    if (!saved) v.alive = false;
  } else r.history.push({ when, text: 'Os lobos não atacaram ninguém.' });
  r.dawn = attacked && !saved ? { id: v.id, name: v.name } : { id: null };
  cue(r, 'amanhecer', 'Amanheceu. Todos abram os olhos. ' + (r.dawn.id ? `${v.name} não sobreviveu à noite.` : 'Ninguém morreu nesta noite.'));
  arm(r, T.dawn, () => { if (!checkWin(r)) startDay(r, false); });
  push(r);
}
function startDay(r, first) {
  if (first) r.day++;
  r.phase = 'dia'; r.step = null;
  r.players.forEach(p => p.ready = false);
  cue(r, 'dia', first ? 'É dia na cidade. A discussão está aberta.' : 'A discussão está aberta.');
  showClock(r, r.settings.discussion * 1000);
  arm(r, r.settings.discussion * 1000, () => startVote(r, null));
  push(r);
}
const readyNeed = r => Math.floor(alive(r).filter(p => !p.bot).length / 2) + 1;
function maybeVote(r) { if (r.phase === 'dia' && alive(r).filter(p => p.ready && !p.bot).length >= readyNeed(r)) startVote(r, null); }
function startVote(r, candidates) {
  r.phase = 'voto'; r.votes = new Map(); r.candidates = candidates; r.runoff = !!candidates; r.closing = false;
  cue(r, 'voto', candidates ? 'Houve empate. Votem de novo, só entre os empatados.' : 'Hora de votar. Escolha em segredo, no celular, quem deve ser banido.');
  showClock(r, r.settings.vote * 1000);
  arm(r, r.settings.vote * 1000, () => endVote(r));
  push(r);
  botsAct(r);
}
function castVote(r, p, target) {
  if (r.phase !== 'voto' || !p.alive || r.closing) fail('A votação não está aberta para você.');
  if (r.votes.has(p.id)) fail('Seu voto já foi registrado.');
  if (target !== 'branco' && !targetsFor(r, p).includes(target)) fail('Você não pode votar nessa pessoa.');
  r.votes.set(p.id, target);
  checkVotes(r);
}
function checkVotes(r) {
  if (!r.closing && alive(r).every(p => r.votes.has(p.id))) { r.closing = true; arm(r, T.voteEnd, () => endVote(r)); }
}
function endVote(r) {
  const tally = new Map();
  let blank = 0;
  for (const p of alive(r)) {
    const t = r.votes.get(p.id);
    if (t && t !== 'branco' && byId(r, t)?.alive) tally.set(t, (tally.get(t) || 0) + 1); else blank++;
  }
  r.votes = new Map(); // quem votou em quem é apagado aqui e nunca sai do servidor
  const counts = [...tally].map(([id, n]) => ({ id, name: nameOf(r, id), n })).sort((a, b) => b.n - a.n || a.name.localeCompare(b.name));
  const top = counts.filter(c => c.n === counts[0].n);
  const when = `Dia ${r.day}`;
  if (top.length > 1 && !r.runoff) {
    r.firstCounts = counts;
    r.history.push({ when, text: `Empate entre ${top.map(c => c.name).join(', ')}.` });
    return startVote(r, top.map(c => c.id));
  }
  const out = top.length === 1 ? byId(r, top[0].id) : null;
  if (out) {
    out.alive = false;
    r.lastBanished = { id: out.id, name: out.name, wolf: out.role === 'lobo' };
    r.history.push({ when, text: `A cidade baniu ${out.name} (${ROLE_NAME[out.role]}).` });
  } else r.history.push({ when, text: 'Ninguém foi banido.' });
  r.phase = 'resultado'; r.clock = null; r.candidates = null;
  r.result = { counts, blank, out: out ? out.name : null, tie: top.length > 1 };
  cue(r, 'resultado', out ? `A cidade decidiu. ${out.name} recebeu mais votos e sai da cidade.` : (top.length > 1 ? 'Novo empate. Ninguém sai da cidade hoje.' : 'Ninguém recebeu votos. Ninguém sai da cidade hoje.'));
  arm(r, T.result, () => { if (!checkWin(r)) startNight(r); });
  push(r);
}
function checkWin(r) {
  const a = alive(r), wolves = a.filter(p => p.role === 'lobo').length;
  const winner = wolves === 0 ? 'cidade' : (a.length - wolves <= wolves ? 'lobos' : null);
  if (!winner) return false;
  r.votes = new Map(); r.winner = winner; r.phase = 'fim'; r.step = null; r.clock = null; r.paused = false;
  clearTimer(r);
  cue(r, winner === 'cidade' ? 'vitoria' : 'derrota', winner === 'cidade' ? 'Todos os lobisomens foram eliminados. A cidade venceu!' : 'Os lobisomens dominaram a cidade. A alcateia venceu!');
  push(r);
  return true;
}
function toLobby(r) {
  resetGame(r);
  r.phase = 'lobby'; r.cue = null;
  r.players.forEach(p => Object.assign(p, { playing: false, alive: false, role: null, ready: false, notes: [] }));
}
// Alguém saiu ou foi removido no meio da partida.
function dropPlayer(r, p) {
  for (const c of p.conns) { sse(c, 'gone', {}); c.end(); }
  p.conns.clear();
  const running = p.playing && !['lobby', 'fim'].includes(r.phase);
  if (!running) r.players = r.players.filter(x => x !== p);
  else {
    if (p.alive) r.history.push({ when: r.phase === 'noite' ? `Noite ${r.night}` : `Dia ${r.day}`, text: `${p.name} deixou a partida.` });
    p.alive = false; p.left = true; p.token = crypto.randomBytes(18).toString('hex');
    r.votes.delete(p.id); r.picks.delete(p.id);
    if (r.paused) resume(r);
    if (r.phase === 'noite') { if (r.step?.sub === 'agir' && r.step.role === 'lobo' && !r.step.done) checkPack(r); }
    else if (r.phase !== 'amanhecer' && r.phase !== 'resultado' && !checkWin(r)) {
      if (r.phase === 'cartas') maybeLeaveCards(r);
      else if (r.phase === 'dia') maybeVote(r);
      else if (r.phase === 'voto') {
        // libera quem tinha votado em quem saiu
        for (const [k, t] of r.votes) if (t === p.id) r.votes.delete(k);
        checkVotes(r);
      }
    }
  }
  if (r.hostId === p.id) { const keep = r.players; r.players = keep.filter(x => !x.left); newHost(r); r.players = keep; }
  if (!r.players.some(x => !x.bot && !x.left)) { clearTimer(r); rooms.delete(r.code); }
}

/* ---------- Robôs para testar a sala ---------- */
function botsAct(r) {
  const game = r.game, phase = r.phase, step = r.step, cand = r.candidates;
  const run = () => {
    if (rooms.get(r.code) !== r || r.game !== game || r.phase !== phase || r.step !== step || r.candidates !== cand) return;
    if (r.paused) return void setTimeout(run, 1000);
    try {
      if (phase === 'voto') { for (const b of alive(r)) if (b.bot && !r.votes.has(b.id)) { const ts = targetsFor(r, b); castVote(r, b, ts.length ? pick(ts) : 'branco'); } }
      else {
        const actors = aliveRole(r, step.role), bots = actors.filter(p => p.bot);
        if (!bots.length || step.done || step.sub !== 'agir') return;
        if (step.role === 'lobo') {
          if (bots.length < actors.length) return; // segue a escolha do lobo humano
          const t = pick(targetsFor(r, bots[0]));
          bots.forEach(b => r.picks.set(b.id, t)); checkPack(r);
        } else for (const b of bots) { const ts = targetsFor(r, b); if (ts.length || step.role === 'necromante') nightAct(r, b, ts.length ? pick(ts) : null); }
      }
      push(r);
    } catch (e) { if (!(e instanceof GameError)) console.error(e); }
  };
  if (alive(r).some(p => p.bot)) setTimeout(run, (2500 + crypto.randomInt(2500)) * SCALE);
}

/* ---------- O que cada celular pode ver ---------- */
function view(r, p) {
  const now = r.paused ? r.pausedAt : Date.now();
  const lobby = r.phase === 'lobby', over = r.phase === 'fim';
  const v = {
    code: r.code, phase: r.phase, day: r.day, night: r.night, paused: r.paused, settings: r.settings,
    game: r.game, hostName: nameOf(r, r.hostId),
    me: { id: p.id, name: p.name, host: p.id === r.hostId, playing: p.playing, alive: p.alive, ready: p.ready, role: p.role, notes: p.notes },
    players: r.players.filter(x => lobby || x.playing).map(x => ({ id: x.id, name: x.name, bot: x.bot, host: x.id === r.hostId, online: x.bot || x.conns.size > 0, alive: x.alive, left: !!x.left, ready: r.phase === 'cartas' ? x.ready : undefined, role: over ? x.role : undefined })),
    comp: lobby ? comp(r) : r.comp,
    clock: r.clock ? { left: Math.max(0, r.clock.end - now), total: r.clock.total } : null,
    cue: r.cue ? { id: r.cue.id, key: r.cue.key, text: r.cue.text, age: Date.now() - r.cue.at } : null
  };
  if (lobby) { v.problem = startProblem(r); v.custom = !!r.custom; }
  if (p.role === 'lobo') v.me.mates = inGame(r).filter(x => x.role === 'lobo' && x !== p).map(x => x.name);
  if (r.phase === 'noite' && r.step) {
    v.step = { role: r.step.role, sub: r.step.sub };
    if (p.alive && p.role === r.step.role && r.step.sub === 'agir') {
      v.act = { targets: targetsFor(r, p), chosen: r.picks.get(p.id) || null, done: r.step.done };
      if (p.role === 'lobo') v.act.pack = aliveRole(r, 'lobo').filter(x => x !== p).map(x => ({ name: x.name, target: r.picks.get(x.id) || null }));
      if (p.role === 'vidente') v.act.info = r.step.info;
      if (p.role === 'necromante') v.act.info = r.lastBanished ? { name: r.lastBanished.name, wolf: r.lastBanished.wolf } : null;
      if (p.role === 'guarda' && p.lastProtected) v.act.blocked = nameOf(r, p.lastProtected);
    }
  }
  if (r.phase === 'amanhecer') v.dawn = r.dawn;
  if (r.phase === 'dia') v.ready = { n: alive(r).filter(x => x.ready && !x.bot).length, need: readyNeed(r) };
  if (r.phase === 'voto') v.vote = { targets: p.alive ? targetsFor(r, p) : [], voted: r.votes.has(p.id), n: r.votes.size, total: alive(r).length, runoff: r.runoff, tied: r.candidates ? r.candidates.map(id => nameOf(r, id)) : null };
  if (r.phase === 'resultado') v.result = r.result;
  if (over) { v.winner = r.winner; v.history = r.history; }
  return v;
}
function sse(res, event, data) { try { res.write(`event: ${event}\ndata: ${JSON.stringify(data)}\n\n`); } catch { /* conexão já caiu */ } }
function push(r, only) { for (const p of only || r.players) if (p.conns.size) { const v = view(r, p); for (const c of p.conns) sse(c, 'state', v); } }

/* ---------- Ações vindas do celular ---------- */
const onlyHost = (r, p) => { if (p.id !== r.hostId) fail('Só o anfitrião pode fazer isso.'); };
const notPaused = r => { if (r.paused) fail('O jogo está pausado.'); };
const ACTIONS = {
  ping() { return 'silent'; },
  start(r, p) { onlyHost(r, p); if (r.phase !== 'lobby') fail('A partida já começou.'); startGame(r); },
  seen(r, p) { if (r.phase !== 'cartas') return; p.ready = true; maybeLeaveCards(r); },
  force(r, p) { onlyHost(r, p); if (r.phase === 'cartas') begin(r); },
  pick(r, p, b) { notPaused(r); nightAct(r, p, b.target); return 'actors'; },
  ready(r, p) { notPaused(r); if (r.phase !== 'dia' || !p.alive) return; p.ready = !p.ready; maybeVote(r); },
  vote(r, p, b) { notPaused(r); castVote(r, p, b.target); },
  callVote(r, p) { onlyHost(r, p); notPaused(r); if (r.phase === 'dia') startVote(r, null); },
  more(r, p) {
    onlyHost(r, p); notPaused(r); if (r.phase !== 'dia') return;
    const left = Math.min(r.clock.end - Date.now() + 60000 * SCALE, 1800000);
    r.clock = { end: Date.now() + left, total: Math.max(r.clock.total, left) };
    arm(r, left, () => startVote(r, null), true);
  },
  pause(r, p, b) { onlyHost(r, p); b.on === false ? resume(r) : pause(r); },
  again(r, p) { onlyHost(r, p); if (r.phase === 'lobby') return; r.players = r.players.filter(x => !x.left); toLobby(r); },
  bot(r, p) { onlyHost(r, p); if (r.phase !== 'lobby') return; let i = 1; while (r.players.some(x => x.name === 'Robô ' + i)) i++; addPlayer(r, 'Robô ' + i, true); },
  kick(r, p, b) { onlyHost(r, p); const t = byId(r, b.target); if (!t || t === p || t.left) return; dropPlayer(r, t); },
  leave(r, p) { dropPlayer(r, p); },
  settings(r, p, b) { onlyHost(r, p); if (r.phase !== 'lobby') return; for (const k of Object.keys(ALLOWED)) if (ALLOWED[k].includes(b[k])) r.settings[k] = b[k]; },
  comp(r, p, b) {
    onlyHost(r, p); if (r.phase !== 'lobby') return;
    if (b.auto) { r.custom = null; return; }
    if (!r.custom) { const c = comp(r); delete c.cidadao; r.custom = c; }
    const d = b.delta === 1 ? 1 : b.delta === -1 ? -1 : 0;
    if (b.role === 'lobo') r.custom.lobo = Math.min(9, Math.max(1, r.custom.lobo + d));
    else if (SPECIALS.includes(b.role)) r.custom[b.role] = Math.min(1, Math.max(0, r.custom[b.role] + d));
  }
};

/* ---------- HTTP ---------- */
const getRoom = c => rooms.get(String(c || '').toUpperCase().trim());
const auth = (r, t) => r && typeof t === 'string' && t ? r.players.find(p => p.token === t && !p.bot && !p.left) : null;
function readBody(req) {
  return new Promise((ok, no) => {
    let s = '';
    req.setEncoding('utf8');
    req.on('data', d => { s += d; if (s.length > 4096) { no(new GameError('Pedido grande demais.')); req.destroy(); } });
    req.on('end', () => { try { const b = JSON.parse(s || '{}'); ok(b && typeof b === 'object' ? b : {}); } catch { no(new GameError('Pedido inválido.')); } });
    req.on('error', no);
  });
}
function json(res, code, data) { res.writeHead(code, { 'Content-Type': 'application/json; charset=utf-8', 'Cache-Control': 'no-store' }); res.end(JSON.stringify(data)); }

const server = http.createServer(async (req, res) => {
  try {
    const url = new URL(req.url, 'http://x');
    if (req.method === 'GET' || req.method === 'HEAD') {
      if (url.pathname === '/') { res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-cache', 'Referrer-Policy': 'no-referrer', 'X-Content-Type-Options': 'nosniff' }); return res.end(req.method === 'HEAD' ? undefined : PAGE); }
      if (url.pathname === '/health') return json(res, 200, { ok: true });
      if (url.pathname === '/events') return events(req, res, url);
      return json(res, 404, { error: 'Página não encontrada.' });
    }
    if (req.method !== 'POST') return json(res, 405, { error: 'Método não aceito.' });
    const b = await readBody(req);
    if (url.pathname === '/api/create') {
      if (!cleanName(b.name)) fail('Escreva seu nome para entrar.');
      const r = newRoom(), p = addPlayer(r, b.name);
      return json(res, 200, { code: r.code, token: p.token });
    }
    if (url.pathname === '/api/join') {
      const r = getRoom(b.code) || fail('Sala não encontrada. Confira o código.');
      const p = addPlayer(r, b.name);
      push(r);
      return json(res, 200, { code: r.code, token: p.token });
    }
    if (url.pathname === '/api/act') {
      const r = getRoom(b.code), p = auth(r, b.token);
      if (!p) return json(res, 410, { error: 'Esta sala não existe mais.' });
      if (!Object.hasOwn(ACTIONS, b.type)) fail('Ação desconhecida.');
      r.seenAt = Date.now();
      const how = ACTIONS[b.type](r, p, b);
      if (how === 'actors') push(r, inGame(r).filter(x => x.role === p.role));
      else if (how !== 'silent') push(r);
      return json(res, 200, { ok: true });
    }
    json(res, 404, { error: 'Página não encontrada.' });
  } catch (e) {
    if (!(e instanceof GameError)) console.error(e);
    if (!res.headersSent) json(res, e instanceof GameError ? 400 : 500, { error: e instanceof GameError ? e.message : 'Erro no servidor. Tente de novo.' });
  }
});
function events(req, res, url) {
  const r = getRoom(url.searchParams.get('sala')), p = auth(r, url.searchParams.get('t'));
  res.writeHead(200, { 'Content-Type': 'text/event-stream; charset=utf-8', 'Cache-Control': 'no-cache, no-transform', Connection: 'keep-alive', 'X-Accel-Buffering': 'no' });
  if (!p) { sse(res, 'gone', {}); return res.end(); }
  res.write('retry: 1500\n\n');
  const was = p.conns.size;
  p.conns.add(res); r.seenAt = Date.now();
  sse(res, 'state', view(r, p));
  if (!was) push(r, r.players.filter(x => x !== p));
  res.on('close', () => { p.conns.delete(res); if (!p.conns.size) { p.offSince = Date.now(); if (rooms.get(r.code) === r) push(r); } });
}
setInterval(() => {
  const now = Date.now();
  for (const r of rooms.values()) {
    for (const p of r.players) for (const c of p.conns) c.write(': ok\n\n');
    const h = byId(r, r.hostId);
    if ((!h || (!h.conns.size && now - h.offSince > 30000)) && r.players.some(p => !p.bot && p.conns.size)) { newHost(r); push(r); }
    if (r.players.some(p => p.conns.size)) r.seenAt = now;
    else if (now - r.seenAt > 1800000) { clearTimer(r); rooms.delete(r.code); }
  }
}, 10000).unref();

server.keepAliveTimeout = 65000;
if (require.main === module) server.listen(PORT, '0.0.0.0', () => console.log('Jin-Rou no ar na porta ' + PORT));
module.exports = { server, rooms };
