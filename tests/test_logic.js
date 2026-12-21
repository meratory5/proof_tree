// node tests/test_logic.js — logic.js の確かめ
'use strict';
const L = require('../js/logic.js');
let fails = 0;
function check(name, cond) {
  if (!cond) { fails++; console.log('NG  ' + name); } else console.log('ok  ' + name);
}

// 読み込みと表示（表示したものを読み直すと同じ式になる）
const forms = [
  'A -> B -> C', '(A -> B) -> C', 'A & B | C', 'A & (B | C)', '~(A & B)', '~~A',
  'A /\\ B \\/ C', 'A <-> B', '_|_ -> A', 'p1 & q\'', '¬A ∨ B → C ∧ D',
];
for (const s of forms) {
  const f = L.parseFormula(s);
  check('読み直し ' + s + ' → ' + L.show(f), L.eq(L.parseFormula(L.show(f)), f));
}
check('→ は右結合', L.eq(L.parseFormula('A -> B -> C'), L.parseFormula('A -> (B -> C)')));
check('→ の右の → には括弧を付けて見せる', L.show(L.parseFormula('A -> B -> C')) === 'A → (B → C)');
check('→ の左の → にも括弧', L.show(L.parseFormula('(A -> B) -> C')) === '(A → B) → C');
check('左の → に括弧', L.show(L.parseFormula('(A -> B) -> C')) === '(A → B) → C');
check('∧ と ∨ が混ざると括弧', L.show(L.parseFormula('A & B | C')) === '(A ∧ B) ∨ C');
check('¬ の後の二項に括弧', L.show(L.parseFormula('~(A & B)')) === '¬(A ∧ B)');

const sq = L.parseSequent('A -> B, A |- B');
check('シーケント', sq.L.length === 2 && sq.R.length === 1);
check('⊢ だけ', L.parseSequent('A |-').R.length === 0);

for (const bad of ['A ->', '(A', 'A B)', 'A $ B', '', '∀ x P x', '∀, P', '∃ x,']) {
  let msg = null;
  try { L.parseSequent(bad); } catch (e) { msg = e.message; }
  check('間違いを見つける「' + bad + '」: ' + msg, msg !== null);
}

// 自動証明（古典論理）
const good = [
  'A -> A', 'A & B -> B & A', 'A | B -> B | A', '(A -> B) -> (B -> C) -> A -> C',
  'A -> ~~A', '~~A -> A', 'A | ~A', '((A -> B) -> A) -> A', '~(A | B) -> ~A & ~B',
  'A & (B | C) -> (A & B) | (A & C)', '_|_ -> A', 'A -> B, A |- B', '(A <-> B) -> (B <-> A)',
];
for (const s of good) {
  const q = L.parseSequent(s);
  check('証明できる ' + s, L.provable(q.L, q.R).ok);
}
const badF = ['A -> B', '(A -> B) -> (B -> A)', 'A | B -> A', '~A'];
for (const s of badF) {
  const q = L.parseSequent(s);
  const r = L.provable(q.L, q.R);
  check('証明できない ' + s + '（反例 ' + (r.cm ? L.counterText(r.cm) : '') + '）', !r.ok);
}
// 反例が本当に式を偽にするか
function evalF(f, T) {
  switch (f.t) {
    case 'atom': return T.has(f.n);
    case 'bot': return false;
    case 'not': return !evalF(f.a, T);
    case 'and': return evalF(f.a, T) && evalF(f.b, T);
    case 'or': return evalF(f.a, T) || evalF(f.b, T);
    case 'imp': return !evalF(f.a, T) || evalF(f.b, T);
  }
}
for (const s of badF) {
  const f = L.parseFormula(s);
  const r = L.provable([], [f]);
  check('反例で偽になる ' + s, !evalF(f, new Set(r.cm.T)));
}

// Lean 4 の記法
check('∧ は右結合', L.eq(L.parseFormula('A ∧ B ∧ C'), L.And(L.Atom('A'), L.And(L.Atom('B'), L.Atom('C')))));
check('∨ は右結合', L.eq(L.parseFormula('A ∨ B ∨ C'), L.Or(L.Atom('A'), L.Or(L.Atom('B'), L.Atom('C')))));
check('∧ は ∨ より強い', L.eq(L.parseFormula('A ∧ B ∨ C'), L.Or(L.And(L.Atom('A'), L.Atom('B')), L.Atom('C'))));
check('左の ∧ に括弧', L.show(L.parseFormula('(A ∧ B) ∧ C')) === '(A ∧ B) ∧ C');
check('入れ子の ∧ にも括弧を付けて見せる', L.show(L.parseFormula('A ∧ B ∧ C')) === 'A ∧ (B ∧ C)');
check('優先順位に頼らず括弧（ド・モルガン）', L.show(L.parseFormula('¬(p ∨ q) → ¬p ∧ ¬q')) === '¬(p ∨ q) → (¬p ∧ ¬q)');
check('括弧を全部: 対偶', L.show(L.parseFormula('(p → q) → ¬q → ¬p'), true) === '(p → q) → ((¬q) → (¬p))');
check('括弧を全部: ∧ の右結合', L.show(L.parseFormula('p ∧ q ∧ r ∨ s'), true) === '(p ∧ (q ∧ r)) ∨ s');
check('括弧を全部で読み直すと同じ式', ['(p → q) → ¬q → ¬p', 'p ∧ q ∧ r ∨ s', '¬(p ∨ q) → ¬p ∧ ¬q', 'p ↔ q']
  .every(x => { const f = L.parseFormula(x); return L.eq(L.parseFormula(L.show(f, true)), f); }));
check('False は ⊥', L.parseFormula('False → A').a.t === 'bot');
check('\\and などを変える', L.expandAbbrev('p \\and q \\to \\not r', true) === 'p ∧ q → ¬ r');
check('打っている途中の \\an は変えない', L.expandAbbrev('p \\an', false) === 'p \\an');
check('空白を打つと変わる', L.expandAbbrev('p \\or ', false) === 'p ∨ ');
check('\\|- は ⊢', L.parseSequent('A \\|- A').L.length === 1);
let tmsg = null;
try { L.parseFormula('True'); } catch (e) { tmsg = e.message; }
check('True は未対応と言う', tmsg && tmsg.includes('True'));

// 自然演繹の自動証明: できた木が規則どおりかを確かめる
function checkND(d, scope) {
  const ok = (c, why) => { if (!c) throw new Error(why + ' @ ' + d.rule + ' ' + L.show(d.f)); };
  const k = d.kids;
  const sub = (i, extra) => checkND(k[i], extra ? new Set([...scope, ...extra.map(v => v.id)]) : scope);
  switch (d.rule) {
    case 'hyp': ok(scope.has(d.v.id), '外れた仮定を使っている'); ok(L.eq(d.f, d.v.f), '仮定の式'); return;
    case '→I': ok(d.f.t === 'imp' && L.eq(d.vars[0].f, d.f.a) && L.eq(k[0].f, d.f.b), '→I'); sub(0, d.vars); return;
    case '¬I': ok(d.f.t === 'not' && L.eq(d.vars[0].f, d.f.a) && k[0].f.t === 'bot', '¬I'); sub(0, d.vars); return;
    case 'RAA': ok(L.eq(d.vars[0].f, L.Not(d.f)) && k[0].f.t === 'bot', 'RAA'); sub(0, d.vars); return;
    case '∧I': ok(d.f.t === 'and' && L.eq(k[0].f, d.f.a) && L.eq(k[1].f, d.f.b), '∧I'); sub(0); sub(1); return;
    case '∧E': ok(k[0].f.t === 'and' && (L.eq(k[0].f.a, d.f) || L.eq(k[0].f.b, d.f)), '∧E'); sub(0); return;
    case '∨I左': ok(d.f.t === 'or' && L.eq(k[0].f, d.f.a), '∨I左'); sub(0); return;
    case '∨I右': ok(d.f.t === 'or' && L.eq(k[0].f, d.f.b), '∨I右'); sub(0); return;
    case '∨E':
      ok(k[0].f.t === 'or' && L.eq(d.vars[0].f, k[0].f.a) && L.eq(d.vars[1].f, k[0].f.b)
        && L.eq(k[1].f, d.f) && L.eq(k[2].f, d.f), '∨E');
      sub(0); checkND(k[1], new Set([...scope, d.vars[0].id])); checkND(k[2], new Set([...scope, d.vars[1].id]));
      return;
    case '→E': ok(k[0].f.t === 'imp' && L.eq(k[0].f.b, d.f) && L.eq(k[1].f, k[0].f.a), '→E'); sub(0); sub(1); return;
    case '¬E': ok(d.f.t === 'bot' && k[0].f.t === 'not' && L.eq(k[1].f, k[0].f.a), '¬E'); sub(0); sub(1); return;
    case '⊥E': ok(k[0].f.t === 'bot', '⊥E'); sub(0); return;
    // 一階述語論理。固有変数の条件: a は結論にも、外していない仮定にも出てこない
    case '∀I': {
      ok(d.f.t === 'all' && L.eq(k[0].f, L.inst(d.f, d.eigen)), '∀I');
      ok(!L.freeVars(d.f).has(d.eigen), '∀I の固有変数が結論にある');
      ok(openHyps(k[0]).every(v => !L.freeVars(v.f).has(d.eigen)), '∀I の固有変数が仮定にある');
      sub(0); return;
    }
    case '∀E': ok(k[0].f.t === 'all' && L.eq(d.f, L.inst(k[0].f, d.term)), '∀E'); sub(0); return;
    case '∃I': ok(d.f.t === 'ex' && L.eq(k[0].f, L.inst(d.f, d.term)), '∃I'); sub(0); return;
    case '∃E': {
      ok(k[0].f.t === 'ex' && L.eq(d.vars[0].f, L.inst(k[0].f, d.eigen)) && L.eq(k[1].f, d.f), '∃E');
      ok(!L.freeVars(d.f).has(d.eigen) && !L.freeVars(k[0].f).has(d.eigen), '∃E の固有変数が結論にある');
      ok(openHyps(k[1]).every(v => v.id === d.vars[0].id || !L.freeVars(v.f).has(d.eigen)), '∃E の固有変数が仮定にある');
      sub(0); checkND(k[1], new Set([...scope, d.vars[0].id])); return;
    }
  }
  throw new Error('知らない規則 ' + d.rule);
}
// 外していない仮定（d の中で外されない hyp の葉）
function openHyps(d, closed = new Set(), acc = []) {
  if (d.rule === 'hyp') { if (!closed.has(d.v.id)) acc.push(d.v); return acc; }
  const c2 = d.vars ? new Set([...closed, ...d.vars.map(v => v.id)]) : closed;
  if (d.rule === '∨E') { openHyps(d.kids[0], closed, acc); openHyps(d.kids[1], new Set([...closed, d.vars[0].id]), acc); openHyps(d.kids[2], new Set([...closed, d.vars[1].id]), acc); return acc; }
  if (d.rule === '∃E') { openHyps(d.kids[0], closed, acc); openHyps(d.kids[1], c2, acc); return acc; }
  d.kids.forEach(k => openHyps(k, c2, acc));
  return acc;
}
function usesRAA(d) { return d.rule === 'RAA' || d.kids.some(usesRAA); }
const ndCases = [
  ['A -> A', false], ['A & B -> B & A', false], ['A | B -> B | A', false],
  ['(A -> B) -> (B -> C) -> A -> C', false], ['A -> ~~A', false], ['~(A | B) -> ~A & ~B', false],
  ['A & (B | C) -> (A & B) | (A & C)', false], ['False -> A', false], ['A -> B, A |- B', false],
  ['~~(A | ~A)', false], ['(A -> B) -> ~B -> ~A', false], ['((A & B) -> C) -> A -> B -> C', false],
  ['((A | B) -> C) -> (A -> C) & (B -> C)', false], ['~~~A -> ~A', false], ['(A <-> B) -> (B <-> A)', false],
  ['((A -> B) -> C) -> (B -> C)', false],
  ['~~A -> A', true], ['A | ~A', true], ['((A -> B) -> A) -> A', true], ['~(A & B) -> ~A | ~B', true],
  ['(A -> B) | (B -> A)', true],
];
for (const [s, classical] of ndCases) {
  const q = L.parseSequent(s);
  let r = null, err = null;
  try {
    r = L.ndProve(q.L, q.R[0]);
    if (r) {
      checkND(r.proof, new Set(r.premVars.map(v => v.id)));
      if (!L.eq(r.proof.f, q.R[0])) throw new Error('結論が違う');
    }
  } catch (e) { err = e.message; }
  check('自然演繹で自動証明 ' + s + (err ? '（' + err + '）' : ''),
    !err && r && r.classical === classical && usesRAA(r.proof) === classical);
}
for (const [s, classical] of ndCases) {
  const q = L.parseSequent(s);
  check('直観主義で ' + (classical ? '証明できない ' : '証明できる ') + s, L.provableI(q.L, q.R[0]) === !classical);
}
check('証明できない式は null', L.ndProve([], L.parseFormula('(A -> B) -> (B -> A)')) === null);

// 画面の「ヒント → この一手を使う」を押し続けたとき、必ず最後まで閉じるか。
// 画面はヒントを 1 つの答え（plan）に沿って出し、一手進めると子の目標に答えの続きを渡す。
// ここでは、画面の ndApply と同じ子の目標を作り、答えの続きがその目標と食い違わないかを見る。
// （2026-12-20: p ∨ q → q ∨ p などで、ヒントのたびに解き直していたため手が無限に続いた不具合の再発を防ぐ）
function hintSteps(ctx, goal, d, depth) {
  if (depth > 60) throw new Error('終わらない');
  if (ctx.some(h => L.eq(h, goal))) return;      // 仮定と同じ目標は自動で閉じる
  if (!d) {
    const r = L.ndProve(ctx, goal);
    if (!r) throw new Error('証明できない目標になった: ' + L.show(goal));
    d = r.proof;
  }
  if (!L.eq(d.f, goal)) throw new Error('答えと目標が食い違う: ' + L.show(d.f) + ' / ' + L.show(goal));
  const g = goal, m = d.kids[0] && d.kids[0].f, k = d.kids;
  const go = (c, x, dk) => hintSteps(c, x, dk, depth + 1);
  switch (d.rule) {
    case 'hyp': throw new Error('仮定で閉じる答えなのに、その仮定が無い: ' + L.show(g));
    case '→I': return go([...ctx, g.a], g.b, k[0]);
    case '¬I': return go([...ctx, g.a], L.Bot, k[0]);
    case '∧I': go(ctx, g.a, k[0]); return go(ctx, g.b, k[1]);
    case '∨I左': return go(ctx, g.a, k[0]);
    case '∨I右': return go(ctx, g.b, k[0]);
    case '∧E': return go(ctx, m, k[0]);
    case '→E': case '¬E': go(ctx, m, k[0]); return go(ctx, m.a, k[1]);
    case '∨E': go(ctx, m, k[0]); go([...ctx, m.a], g, k[1]); return go([...ctx, m.b], g, k[2]);
    case '⊥E': return go(ctx, L.Bot, k[0]);
    case 'RAA': return go([...ctx, L.Not(g)], L.Bot, k[0]);
  }
  throw new Error('知らない規則 ' + d.rule);
}
const hintCases = [...ndCases.map(c => c[0]),
  'p ∨ q → q ∨ p', '(p ∨ q) ∨ r → p ∨ q ∨ r', 'p ∨ q, ¬p ⊢ q', '(p → r) → (q → r) → p ∨ q → r',
  'p ∧ (q ∨ r) → p ∧ q ∨ p ∧ r', 'p ∧ q ∨ p ∧ r → p ∧ (q ∨ r)', '¬(p ∧ q) → ¬p ∨ ¬q', '(p ∨ q) ∧ ¬p → q'];
for (const s of hintCases) {
  const q = L.parseSequent(s);
  let err = null;
  try { hintSteps(q.L, q.R[0], null, 0); } catch (e) { err = e.message; }
  check('ヒントをたどると閉じる ' + s + (err ? '（' + err + '）' : ''), !err);
}

// 真理値表: 反例の行があるのは、古典論理で証明できないときだけ
for (const s of [...good, ...badF, 'p ∨ q, ¬p ⊢ q', 'p ⊢ q']) {
  const q = L.parseSequent(s);
  const t = L.truthTable(q.L, q.R);
  check('真理値表と G3c が合う ' + s, t.rows.some(r => r.counter) === !L.provable(q.L, q.R).ok);
}
check('真理値表の行の数', L.truthTable([], [L.parseFormula('p → q → r')]).rows.length === 8);
// 問題集の種類（直観主義 / 古典だけ / 証明できない）が正しいか
for (const lv of require('../js/problems.js')) for (const [s, kind] of lv.items) {
  const q = L.parseSequent(s);
  const c = L.provable(q.L, q.R).ok, i = c && L.provableI(q.L, q.R[0]);
  check('問題集 ' + s + ' は ' + kind, kind === (i ? 'i' : c ? 'c' : 'x'));
}
// ---- 一階述語論理 ----
check('∀ を読む', L.show(L.parseFormula('\\forall x, \\exists y, R x y')) === '∀ x, ∃ y, R x y');
check('∀ は右の端まで', L.eq(L.parseFormula('∀ x, P x → Q x'), L.All('x', L.parseFormula('P x → Q x'))));
check('束縛変数の名前は比べない', L.eq(L.parseFormula('∀ x, P x'), L.parseFormula('∀ y, P y')));
check('自由変数は比べる', !L.eq(L.parseFormula('∀ x, P a'), L.parseFormula('∀ x, P b')));
check('代入で名前がぶつからない', L.show(L.subst(L.parseFormula('∀ y, R x y'), 'x', 'y')) === '∀ a, R y a');
check('∀ を左に置くと括弧', L.show(L.parseFormula('(∀ x, P x) → q')) === '(∀ x, P x) → q');
for (const s of ['∀ x, P x → Q x', '(∀ x, P x) ∧ ∃ y, Q y', '¬∃ x, P x ∨ Q x', 'p → ∀ x, ∃ y, R x y']) {
  const f = L.parseFormula(s);
  check('一階の式の読み直し ' + s, L.eq(L.parseFormula(L.show(f)), f) && L.eq(L.parseFormula(L.show(f, true)), f));
}
// kind: i = 直観主義でも, c = 古典でだけ, x = 証明できない（反例がある）, u = 分からない（探しきれない）
const folCases = [
  ['∀ x, P x ⊢ P a', 'i'], ['(∀ x, P x → Q x) → (∀ x, P x) → ∀ x, Q x', 'i'], ['(∃ x, ∀ y, R x y) → ∀ y, ∃ x, R x y', 'i'],
  ['¬(∀ x, P x) → ∃ x, ¬P x', 'c'], ['(∀ x, P x) → ∃ x, P x', 'i'], ['∃ x, P x → ∀ y, P y', 'c'],
  ['(∃ x, P x ∧ Q x) → (∃ x, P x) ∧ ∃ x, Q x', 'i'], ['(∀ x, P x) ∧ (∀ x, Q x) → ∀ x, P x ∧ Q x', 'i'],
  ['¬(∃ x, P x) → ∀ x, ¬P x', 'i'], ['(∀ x, ¬P x) → ¬∃ x, P x', 'i'], ['(∃ x, ¬P x) → ¬∀ x, P x', 'i'],
  ['(∀ x, ¬¬P x) → ¬¬∀ x, P x', 'c'], ['∀ x, P x → Q x, P a ⊢ Q a', 'i'], ['(∀ x, p) → p', 'i'],
  ['(∃ x, P x) → ∀ x, P x', 'x'], ['(∀ x, P x ∨ Q x) → (∀ x, P x) ∨ ∀ x, Q x', 'x'],
  ['(∃ x, P x) ∧ (∃ x, Q x) → ∃ x, P x ∧ Q x', 'x'], ['∀ x, ∃ y, R x y ⊢ ∃ y, R y y', 'u'],
  ['(∀ y, ∃ x, R x y) → ∃ x, ∀ y, R x y', 'u'],
];
for (const [s, kind] of folCases) {
  const q = L.parseSequent(s);
  const pr = L.provable(q.L, q.R);
  let err = null, got;
  try {
    if (!pr.ok) {
      got = 'x';
      const M = { dom: pr.cm.dom, T: new Set(pr.cm.T) };
      if (!q.L.every(f => L.evalFO(f, M)) || q.R.some(f => L.evalFO(f, M))) err = '反例が反例になっていない';
    } else if (pr.unknown) got = 'u';
    else {
      const r = L.ndProve(q.L, q.R[0]);
      checkND(r.proof, new Set(r.premVars.map(v => v.id)));
      if (!L.eq(r.proof.f, q.R[0])) err = '結論が違う';
      if (usesRAA(r.proof) !== r.classical) err = 'RAA の印が違う';
      got = r.classical ? 'c' : 'i';
    }
  } catch (e) { err = e.message; }
  check('一階述語論理 ' + s + ' は ' + kind + (err ? '（' + err + '）' : '（' + got + '）'), !err && got === kind);
}
console.log(fails ? fails + ' 件 NG' : 'すべて ok');
process.exit(fails ? 1 : 0);
