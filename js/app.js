// app.js — 画面。自然演繹（目標から上へ組み立てる）とシーケント計算（式を押して分解する）
'use strict';
(function () {
  const L = window.Logic;
  const $ = s => document.querySelector(s);
  const el = (tag, cls, text) => {
    const e = document.createElement(tag);
    if (cls) e.className = cls;
    if (text != null) e.textContent = text;
    return e;
  };
  const html = (tag, cls, h) => { const e = el(tag, cls); e.innerHTML = h; return e; };
  const show = f => L.show(f);
  // 式を HTML に（原子式は斜体。LaTeX の数式と同じ）。show の結果には < > & が出ない
  // （<sup> などのタグの中は変えない）
  const texHTML = s => s.replace(/<[^>]*>|[A-Za-z][A-Za-z0-9_']*/g, m => m[0] === '<' ? m : '<i>' + m + '</i>');
  // 式の HTML。部分式ごとに <span class="sf"> で包み、記号は <span class="op">。
  // 証明木の中でマウスを乗せた部分式だけを濃く残す（下の mouseover）
  const FM_H = {
    atom: n => '<i>' + n + '</i>',
    op: s => '<span class="op">' + s + '</span>',
    wrap: s => '<span class="sf">' + s + '</span>',
  };
  const fullParens = () => { const c = document.getElementById('fullparen'); return !!(c && c.checked); };
  const fm = f => '<span class="m">' + L.show(f, fullParens(), FM_H) + '</span>';
  const sup = n => '<sup>' + n + '</sup>';


  // ---- 規則の説明 ----
  const ND_NAME = { '∨I左': '∨I', '∨I右': '∨I', hyp: '仮定' };
  const ndName = r => ND_NAME[r] || r;
  const ND_DESC = {
    'hyp': '目標と同じ式が、いま使える仮定にあれば、それで閉じる。',
    '→I': 'A → B を示すには、A を仮定して B を示す。仮定 [A] には番号が付き、この段で「外れる」。',
    '∧I': 'A ∧ B を示すには、A と B をそれぞれ示す。',
    '∨I左': 'A ∨ B を示すには、A を示せばよい。',
    '∨I右': 'A ∨ B を示すには、B を示せばよい。',
    '¬I': '¬A を示すには、A を仮定して矛盾（⊥）を示す。',
    '∧E': 'A ∧ B（または B ∧ A）が示せれば、そこから A を取り出せる。',
    '→E': 'X → A と X が示せれば、A が言える（三段論法、モーダスポネンス）。',
    '∨E': 'X ∨ Y があるとき、X と仮定しても Y と仮定しても目標が言えれば、目標が言える（場合分け）。',
    '¬E': '¬X と X が両方示せれば、矛盾（⊥）。',
    '⊥E': '矛盾（⊥）からは何でも言える（爆発律）。',
    'RAA': '¬A を仮定して矛盾を示せば、A が言える（背理法）。古典論理でだけ使える。',
  };
  Object.assign(ND_DESC, {
    '∀I': '∀ x, A(x) を示すには、まだどこにも出てこない新しい名前 a で A(a) を示す。a について何も仮定していないので、どの x でも言える。',
    '∀E': '∀ x, A(x) が示せれば、x に好きなもの t を入れた A(t) が言える。',
    '∃I': '∃ x, A(x) を示すには、あるもの t について A(t) を示せばよい（t は自分で選ぶ）。',
    '∃E': '∃ x, A(x) が示せれば、まだどこにも出てこない変数 a で A(a) を仮定して、目標を示せばよい（a は目標にも、ほかの仮定にも出てこない）。',
  });
  const ND_ARGQ = {
    '∀E': g => '「∀ x, A(x)」の形で、x に何かを入れると ' + g + ' になる式を選ぶか入れる。',
    '∃E': () => '使う「∃ x, A(x)」の形の式を選ぶか入れる。',
    '∃I': g => g + ' の x に入れるもの（a のような名前）を選ぶか入れる。',
    '∧E': g => '「' + g + ' ∧ X」か「X ∧ ' + g + '」の形の式を選ぶか入れる。その式を示す目標に変わる。',
    '→E': g => '「X → ' + g + '」の形の式を選ぶか入れる。その式と X の 2 つを示す目標に変わる。',
    '∨E': () => '場合分けに使う「X ∨ Y」の形の式を選ぶか入れる。',
    '¬E': () => '「¬X」の形の式を選ぶか入れる。¬X と X の 2 つを示す目標に変わる。',
  };
  const SEQ_DESC = {
    '∧L': '左の A ∧ B を、A と B の 2 つに分ける。',
    '∧R': '右の A ∧ B は、A の場合と B の場合の 2 つに分かれる。',
    '∨L': '左の A ∨ B は、A の場合と B の場合の 2 つに分かれる。',
    '∨R': '右の A ∨ B を、A と B の 2 つに分ける。',
    '→L': '左の A → B は、「右に A」と「左に B」の 2 つに分かれる。',
    '→R': '右の A → B を、A を左へ、B を右へ。',
    '¬L': '左の ¬A を、右の A にする。',
    '¬R': '右の ¬A を、左の A にする。',
    'Ax': '左と右に同じ式があれば、それで閉じる（公理）。',
    '∀R': '右の ∀ x, A(x) を、まだどこにも出てこない変数 a で A(a) にする。',
    '∃L': '左の ∃ x, A(x) を、まだどこにも出てこない変数 a で A(a) にする。',
    '∀L': '左の ∀ x, A(x) はそのまま残し、x に t を入れた A(t) を左に足す（何度でも使える）。',
    '∃R': '右の ∃ x, A(x) はそのまま残し、x に t を入れた A(t) を右に足す（何度でも使える）。',
    '⊥L': '左に ⊥ があれば、それで閉じる。',
  };
  const CONN = { and: '∧', or: '∨', imp: '→', not: '¬', all: '∀', ex: '∃' };
  const TERM_RE = /^[A-Za-z][A-Za-z0-9_']*$/;
  // n（目標の節）で使っている名前（固有変数を選ぶときに避ける）
  function nodeNames(n, extra = []) {
    const u = new Set();
    n.ctx.forEach(h => L.allNames(h.f, u));
    [n.goal, ...extra].forEach(f => L.allNames(f, u));
    return u;
  }
  // ∀ x, A に項を入れて g になる項（無ければ null）
  function findTerm(q, g, more = []) {
    const cands = [...L.freeVars(g), ...more, 'a'];
    return cands.find(t => L.eq(L.inst(q, t), g)) || null;
  }
  // 項の候補: いま出てくる自由変数
  function termCands(n) {
    const u = new Set();
    n.ctx.forEach(h => L.freeVars(h.f, [], u));
    L.freeVars(n.goal, [], u);
    return [...u].sort();
  }

  // ---- 状態 ----
  const S = { mode: 'nd', nd: null, seq: null, explain: false };
  let uid = 0;

  const provCache = new Map();
  function provable(Ls, Rs) {
    const k = Ls.map(L.key).join(',') + '⊢' + Rs.map(L.key).join(',');
    if (!provCache.has(k)) {
      let r;
      try { r = L.provable(Ls, Rs); } catch (e) { r = { ok: true, unknown: true }; }
      provCache.set(k, r);
    }
    return provCache.get(k);
  }
  // 直観主義モード（自然演繹だけ）: RAA を使わない
  const intu = () => { const c = document.getElementById('intu'); return !!(c && c.checked) && S.mode === 'nd'; };
  const provICache = new Map();
  // 自然演繹の目標が示せるか。{ok, classicalOnly（古典なら示せる）, cm（反例）}
  function goalStatus(Ls, g) {
    const pr = provable(Ls, [g]);
    if (!intu() || !pr.ok || pr.unknown) return pr;
    const k = Ls.map(L.key).join(',') + '⊢' + L.key(g);
    if (!provICache.has(k)) {
      let ok;
      try { ok = L.provableI(Ls, g); } catch (e) { ok = true; }
      provICache.set(k, ok);
    }
    return provICache.get(k) ? pr : { ok: false, classicalOnly: true };
  }

  // info: 式の性質などの札（灰色の小さな札）。そうでなければ、間違いの知らせ（赤い字）
  function setMsg(text, info) {
    const m = $('#msg');
    m.innerHTML = text || '';
    m.className = !text ? '' : info ? 'tag' : 'err';
    m.title = m.textContent;   // 長くて切れたときは、マウスを乗せると全部読める
  }

  // ---- 元に戻す・やり直す ----
  // 1 手ごとに、木の全体を写して取っておく（structuredClone は中の参照のつながりも写す）
  const snap = st => structuredClone({ root: st.root, sel: st.sel, next: st.next, parts: st.parts, psel: st.psel });
  function restore(st, s) {
    st.root = s.root; st.sel = s.sel;
    if (s.next !== undefined) st.next = s.next;
    if (s.parts !== undefined) { st.parts = s.parts; st.psel = s.psel; }
    st.pending = null; st.hint = null; st.ppending = null;
  }
  // 木を変える操作は、すべてこれを通す。失敗したら元に戻す。
  function act(st, fn) {
    const before = snap(st);
    try {
      fn();
      st.undo.push(before);
      st.moves = (st.moves || 0) + 1;
      st.recorded = false;
      if (st.undo.length > 300) st.undo.shift();
      st.redo = [];
      st.hint = null;
      return true;
    } catch (e) {
      restore(st, before);
      setMsg(e.message);
      return false;
    }
  }
  function undo() {
    const st = S[S.mode];
    if (!st || !st.undo.length) return;
    st.redo.push(snap(st));
    restore(st, st.undo.pop());
    setMsg('');
    update();
  }
  function redo() {
    const st = S[S.mode];
    if (!st || !st.redo.length) return;
    st.undo.push(snap(st));
    restore(st, st.redo.pop());
    setMsg('');
    update();
  }

  // ---- 証明木を描く（共通） ----
  function box(kids, concl, labelHTML) {
    const n = el('div', 'pt-node');
    if (kids) {
      const p = el('div', 'pt-prems');
      kids.forEach(k => p.appendChild(k));
      n.appendChild(p);
      const ln = el('div', 'pt-line');
      if (labelHTML) {
        ln.appendChild(html('span', 'pt-label', labelHTML));
        n.classList.add('has-label');
      }
      n.appendChild(ln);
    }
    n.appendChild(concl);
    return n;
  }

  // 入力欄で \and などを記号に変える
  function abbrevInput(inp) {
    inp.addEventListener('input', () => {
      const v = inp.value, pos = inp.selectionStart;
      const nv = L.expandAbbrev(v, false);
      if (nv === v) return;
      const before = L.expandAbbrev(v.slice(0, pos), false);
      inp.value = nv;
      const c = before.length;
      inp.setSelectionRange(c, c);
    });
  }

  // =====================================================================
  // 自然演繹
  // 節: {id, goal, ctx:[{label, f}], rule, kids, hyp, dis}
  //   ctx = その目標で使える仮定（label=null は最初からの前提）
  // =====================================================================
  function ndNode(goal, ctx) { return { id: ++uid, goal, ctx, rule: null, kids: [], hyp: null, dis: null }; }
  function ndNew(text) {
    const q = L.parseSequent(text);
    if (q.R.length !== 1) throw new Error('自然演繹では、⊢ の右は式 1 つにしてください');
    const st = {
      text, root: ndNode(q.R[0], q.L.map(f => ({ label: null, f }))),
      sel: null, next: 1, pending: null, hint: null, undo: [], redo: [],
      parts: [], psel: [], ppending: null,
    };
    autoClose(st, st.root);
    st.sel = ndOpen(st.root)[0] || null;
    return st;
  }
  function ndOpen(n, acc = []) {
    if (!n.rule) acc.push(n);
    n.kids.forEach(k => ndOpen(k, acc));
    return acc;
  }
  function ndReset(n) { n.rule = null; n.kids = []; n.hyp = null; n.dis = null; n.plan = null; n.eigen = null; n.term = null; }
  function hypText(h) { return h.label == null ? fm(h.f) + '（前提）' : '[' + fm(h.f) + ']' + sup(h.label); }
  function findHyp(n) { return [...n.ctx].reverse().find(h => L.eq(h.f, n.goal)); }
  function autoClose(st, n) {
    if (!$('#autoclose').checked) return;
    ndOpen(n).forEach(o => { const h = findHyp(o); if (h) { o.rule = 'hyp'; o.hyp = h; } });
  }

  function ndApply(st, n, rule, arg) {
    const g = n.goal, ctx = n.ctx;
    const add = (f) => { const label = st.next++; return { ctx: [...ctx, { label, f }], label }; };
    switch (rule) {
      case 'hyp': {
        const h = findHyp(n);
        if (!h) throw new Error('目標と同じ式が、使える仮定の中にありません');
        n.hyp = h;
        break;
      }
      case '→I': { const a = add(g.a); n.dis = a.label; n.kids = [ndNode(g.b, a.ctx)]; break; }
      case '∧I': n.kids = [ndNode(g.a, ctx), ndNode(g.b, ctx)]; break;
      case '∨I左': n.kids = [ndNode(g.a, ctx)]; break;
      case '∨I右': n.kids = [ndNode(g.b, ctx)]; break;
      case '¬I': { const a = add(g.a); n.dis = a.label; n.kids = [ndNode(L.Bot, a.ctx)]; break; }
      case '⊥E': n.kids = [ndNode(L.Bot, ctx)]; break;
      case 'RAA': { const a = add(L.Not(g)); n.dis = a.label; n.kids = [ndNode(L.Bot, a.ctx)]; break; }
      case '∧E':
        if (arg.t !== 'and' || !(L.eq(arg.a, g) || L.eq(arg.b, g)))
          throw new Error('「' + show(g) + ' ∧ X」か「X ∧ ' + show(g) + '」の形の式にしてください');
        n.kids = [ndNode(arg, ctx)];
        break;
      case '→E':
        if (arg.t !== 'imp' || !L.eq(arg.b, g)) throw new Error('「X → ' + show(g) + '」の形の式にしてください');
        n.kids = [ndNode(arg, ctx), ndNode(arg.a, ctx)];
        break;
      case '∨E': {
        if (arg.t !== 'or') throw new Error('「X ∨ Y」の形の式にしてください');
        const a = add(arg.a), b = add(arg.b);
        n.dis = a.label + ',' + b.label;
        n.kids = [ndNode(arg, ctx), ndNode(g, a.ctx), ndNode(g, b.ctx)];
        break;
      }
      case '¬E':
        if (arg.t !== 'not') throw new Error('「¬X」の形の式にしてください');
        n.kids = [ndNode(arg, ctx), ndNode(arg.a, ctx)];
        break;
      case '∀I': {
        const a = L.freshName(nodeNames(n));
        n.eigen = a;
        n.kids = [ndNode(L.inst(g, a), ctx)];
        break;
      }
      case '∀E': {
        if (arg.t !== 'all') throw new Error('「∀ x, A」の形の式にしてください');
        const t = findTerm(arg, g, termCands(n));
        if (t == null) throw new Error(show(arg) + ' の x に何を入れても ' + show(g) + ' になりません');
        n.term = t;
        n.kids = [ndNode(arg, ctx)];
        break;
      }
      case '∃I': {
        if (typeof arg !== 'string' || !TERM_RE.test(arg)) throw new Error('x に入れるものは、a や c1 のような名前にしてください');
        n.term = arg;
        n.kids = [ndNode(L.inst(g, arg), ctx)];
        break;
      }
      case '∃E': {
        if (arg.t !== 'ex') throw new Error('「∃ x, A」の形の式にしてください');
        const e = L.freshName(nodeNames(n, [arg]));
        const a = add(L.inst(arg, e));
        n.dis = a.label;
        n.eigen = e;
        n.kids = [ndNode(arg, ctx), ndNode(g, a.ctx)];
        break;
      }
      default: throw new Error('知らない規則: ' + rule);
    }
    n.rule = rule;
    autoClose(st, n);
  }

  // 自動証明の導出（logic.js の ndProve）を、画面の木の節にする
  function fromDer(d, ctx, scope, st) {
    const n = ndNode(d.f, ctx);
    n.rule = d.rule;
    if (d.rule === 'hyp') { n.hyp = scope.get(d.v.id); return n; }
    if (d.eigen != null) n.eigen = d.eigen;
    if (d.term != null) n.term = d.term;
    const bind = (v, sc, cx) => {
      const h = { label: st.next++, f: v.f };
      return { sc: new Map(sc).set(v.id, h), cx: [...cx, h], label: h.label };
    };
    if (d.rule === '→I' || d.rule === '¬I' || d.rule === 'RAA') {
      const b = bind(d.vars[0], scope, ctx);
      n.dis = b.label;
      n.kids = [fromDer(d.kids[0], b.cx, b.sc, st)];
    } else if (d.rule === '∃E') {
      const a = bind(d.vars[0], scope, ctx);
      n.dis = a.label;
      n.kids = [fromDer(d.kids[0], ctx, scope, st), fromDer(d.kids[1], a.cx, a.sc, st)];
    } else if (d.rule === '∨E') {
      const a = bind(d.vars[0], scope, ctx), b = bind(d.vars[1], scope, ctx);
      n.dis = a.label + ',' + b.label;
      n.kids = [fromDer(d.kids[0], ctx, scope, st), fromDer(d.kids[1], a.cx, a.sc, st), fromDer(d.kids[2], b.cx, b.sc, st)];
    } else {
      n.kids = d.kids.map(k => fromDer(k, ctx, scope, st));
    }
    return n;
  }
  function ndSolve(n) {
    return L.ndProve(n.ctx.map(h => h.f), n.goal, { intuitionistic: intu() });
  }
  // 目標 n を自動の答えで埋める。証明できなければ false
  function ndFill(st, n) {
    const r = ndSolve(n);
    if (!r) return null;
    const scope = new Map(r.premVars.map((v, i) => [v.id, n.ctx[i]]));
    const t = fromDer(r.proof, n.ctx, scope, st);
    n.rule = t.rule; n.kids = t.kids; n.hyp = t.hyp; n.dis = t.dis; n.eigen = t.eigen; n.term = t.term;
    return r;
  }
  function ndAnswer(st, nodes) {
    let bad = 0, classical = 0;
    st.usedAnswer = true;
    const ok = act(st, () => {
      nodes.forEach(o => {
        const r = ndFill(st, o);
        if (!r) bad++; else if (r.classical) classical++;
      });
    });
    if (!ok) { update(); return; }
    st.sel = null;
    const notes = [];
    if (bad) notes.push('証明できない目標が ' + bad + ' 個（' + (intu() ? '直観主義を切ると示せるかも' : '「元に戻す」で戻せる') + '）');
    if (classical) notes.push('背理法を使った答え');
    setMsg(notes.join(' '), !bad);
    S.explain = true;
    update();
  }

  // 次の一手（自動証明の根の規則）
  // ヒントは、1 つの答え（plan）に沿って出す。毎回解き直すと、自動証明が中で作った式と
  // 画面の木の仮定が食い違い、同じ手を何度も勧めてしまう（2026-12-20 に利用者が見つけた）。
  // plan = {d: 導出, scope: 導出の仮定の id → 画面の仮定}
  const hasRAA = d => d.rule === 'RAA' || d.kids.some(hasRAA);
  function ndPlan(n) {
    if (n.plan && L.eq(n.plan.d.f, n.goal) && !(intu() && hasRAA(n.plan.d))) return n.plan;
    const r = ndSolve(n);
    if (!r) return null;
    return { d: r.proof, scope: new Map(r.premVars.map((v, i) => [v.id, n.ctx[i]])) };
  }
  // 一手進めた節 n の子に、答えの続きを渡す
  function passPlan(n, plan) {
    const d = plan.d;
    if (d.rule !== n.rule || d.kids.length !== n.kids.length) return;
    const last = k => k.ctx[k.ctx.length - 1];
    n.kids.forEach((k, i) => {
      let sc = plan.scope;
      if (['→I', '¬I', 'RAA'].includes(d.rule)) sc = new Map(sc).set(d.vars[0].id, last(k));
      if (d.rule === '∨E' && i > 0) sc = new Map(sc).set(d.vars[i - 1].id, last(k));
      if (d.rule === '∃E' && i === 1) sc = new Map(sc).set(d.vars[0].id, last(k));
      // 固有変数の名前が答えと画面で違うと、答えの続きが合わなくなるので渡さない
      if ((d.rule === '∀I' || d.rule === '∃E') && d.eigen !== n.eigen) return;
      if (!k.rule) k.plan = { d: d.kids[i], scope: sc };
    });
  }
  function ndHint(n) {
    let plan;
    try { plan = ndPlan(n); } catch (e) { return { text: e.message }; }
    if (!plan) return { text: intu() && goalStatus(n.ctx.map(h => h.f), n.goal).classicalOnly
      ? 'この目標は、直観主義論理では証明できません（古典論理なら RAA で証明できます）。「元に戻す」で前の手を戻すか、直観主義モードを切ってください。'
      : 'この目標は、いま使える仮定からは証明できません。「元に戻す」で前の手を戻してください。' };
    const d = plan.d, g = n.goal, rule = d.rule;
    const major = d.kids[0] && d.kids[0].f;
    const T = {
      'hyp': () => '目標と同じ式が仮定にあります。「仮定で閉じる」。',
      '→I': () => '目標が「ならば（→）」の形なので →I: ' + fm(g.a) + ' を仮定して、' + fm(g.b) + ' を示します。',
      '∧I': () => '目標が「かつ（∧）」の形なので ∧I: ' + fm(g.a) + ' と ' + fm(g.b) + ' を別々に示します。',
      '¬I': () => '目標が「でない（¬）」の形なので ¬I: ' + fm(g.a) + ' を仮定して、矛盾 ⊥ を示します。',
      '∨I左': () => '「または」の左の ' + fm(g.a) + ' が示せます。∨I（左を示す）。',
      '∨I右': () => '「または」の右の ' + fm(g.b) + ' が示せます。∨I（右を示す）。',
      '∧E': () => fm(major) + ' から、∧E で ' + fm(g) + ' を取り出します。',
      '→E': () => fm(major) + ' を使います（→E）。そのために ' + fm(major.a) + ' も示します。',
      '∨E': () => fm(major) + ' で場合分けします（∨E）。',
      '¬E': () => fm(major) + ' と ' + fm(major.a) + ' から矛盾を出します（¬E）。',
      '⊥E': () => 'まず矛盾 ⊥ を示して、⊥E で目標を出します。',
      'RAA': () => 'このままでは示せません（直観主義論理では証明できない）。背理法 RAA: ' + fm(L.Not(g)) + ' を仮定して、矛盾を示します。',
      '∀I': () => '目標が「すべて（∀）」の形なので ∀I: 新しい変数で ' + fm(L.inst(g, d.eigen)) + ' を示します。',
      '∀E': () => fm(major) + ' の ' + major.v + ' に ' + d.term + ' を入れて、' + fm(g) + ' を得ます（∀E）。',
      '∃I': () => '目標が「ある（∃）」の形です。' + g.v + ' に ' + d.term + ' を入れた ' + fm(L.inst(g, d.term)) + ' を示します（∃I）。',
      '∃E': () => fm(major) + ' を使います（∃E）。そういう変数を 1 つ置いて、目標を示します。',
    };
    const how = { 'hyp': '「仮定で閉じる」', 'RAA': '「そのほか」の RAA', '⊥E': '「そのほか」の ⊥E' }[rule]
      || (['∧E', '→E', '∨E', '¬E', '∀E', '∃E'].includes(rule)
        ? '木の上の使える仮定から、' + fm(major) + ' か、それを含む仮定を押す（または「除去」の ' + ndName(rule) + ' を押して ' + fm(major) + ' を選ぶ）'
        : '「導入」の ' + ndName(rule));
    return { text: T[rule]() + '<br><span class="how">自分でやるなら: ' + how + '</span>', rule, arg: ['∧E', '→E', '∨E', '¬E', '∀E', '∃E'].includes(rule) ? major : rule === '∃I' ? d.term : null, plan };
  }

  function ndCandidates(n, rule) {
    const g = n.goal;
    const pool = L.uniq(n.ctx.flatMap(h => L.subformulas(h.f)));
    switch (rule) {
      case '∧E': return pool.filter(x => x.t === 'and' && (L.eq(x.a, g) || L.eq(x.b, g)));
      case '→E': return pool.filter(x => x.t === 'imp' && L.eq(x.b, g));
      case '∨E': return pool.filter(x => x.t === 'or');
      case '¬E': return pool.filter(x => x.t === 'not');
      case '∀E': return pool.filter(x => x.t === 'all' && findTerm(x, g, termCands(n)) != null);
      case '∃E': return pool.filter(x => x.t === 'ex');
    }
    return [];
  }

  // 仮定 1 つを、いまの目標にどう使えるか（2026-12-22 利用者「やる動作を自分でどう選ぶのか」）。
  // 仮定そのものと、除去で取り出せる中身（∧ の左右、→ の右）を主な式にして、1 手で使える規則を挙げる
  function hypMoves(n, f) {
    const g = n.goal, out = [];
    const path = [];
    (function walk(x) { path.push(x); if (x.t === 'and') { walk(x.a); walk(x.b); } else if (x.t === 'imp') walk(x.b); })(f);
    if (L.eq(f, g)) out.push({ rule: 'hyp', text: '目標と同じ式なので、この仮定で閉じる' });
    path.forEach(x => {
      const inner = x === f ? '' : '（' + fm(f) + ' の中の ' + fm(x) + ' を使う）';
      if (x.t === 'and' && (L.eq(x.a, g) || L.eq(x.b, g))) out.push({ rule: '∧E', arg: x, text: fm(x) + ' から ' + fm(g) + ' を取り出す' + inner });
      if (x.t === 'imp' && L.eq(x.b, g)) out.push({ rule: '→E', arg: x, text: fm(x.a) + ' を示せば、' + fm(x) + ' で ' + fm(g) + ' が出る' + inner });
      if (x.t === 'not' && g.t === 'bot') out.push({ rule: '¬E', arg: x, text: fm(x) + ' と ' + fm(x.a) + ' から矛盾 ⊥ を出す。あとで ' + fm(x.a) + ' を示す' + inner });
      if (x.t === 'all' && findTerm(x, g, termCands(n)) != null) out.push({ rule: '∀E', arg: x, text: fm(x) + ' の ' + x.v + ' に入れて ' + fm(g) + ' を得る' + inner });
    });
    if (f.t === 'or') out.push({ rule: '∨E', arg: f, text: fm(f.a) + ' の場合と ' + fm(f.b) + ' の場合に分けて、どちらでも ' + fm(g) + ' を示す' });
    if (f.t === 'ex') out.push({ rule: '∃E', arg: f, text: '「' + fm(f) + '」を満たすものを 1 つ置いて、' + fm(g) + ' を示す' });
    if (f.t === 'bot' && g.t !== 'bot') out.push({ rule: '⊥E', text: '矛盾 ⊥ からは何でも言える。上にできる ⊥ は、この仮定で閉じる' });
    return out;
  }
  // すぐには使えない仮定に、何が取り出せるかを書く
  function hypWhy(n, f) {
    const g = n.goal;
    if (g.t === 'or' && (L.eq(g.a, f) || L.eq(g.b, f)))
      return '目標 ' + fm(g) + ' の' + (L.eq(g.a, f) ? '左' : '右') + 'がこの仮定と同じです。「導入」の ∨I（' + (L.eq(g.a, f) ? '左' : '右') + 'を示す）で目標を ' + fm(f) + ' にすると、この仮定で閉じられます。';
    switch (f.t) {
      case 'and': return 'この仮定から取り出せるのは ' + fm(f.a) + ' と ' + fm(f.b) + '。いまの目標 ' + fm(g) + ' はそのどちらでもないので、ここではまだ使えません。';
      case 'imp': return fm(f.a) + ' を示せば ' + fm(f.b) + ' が手に入ります。目標が ' + fm(f.b) + ' になったところで使えます（→E）。';
      case 'not': return '目標が矛盾 ⊥ のときに使えます（¬E: ' + fm(f) + ' と ' + fm(f.a) + ' から ⊥）。目標を ⊥ にするのは、¬I・RAA・⊥E です。';
      case 'all': return fm(f) + ' の ' + f.v + ' に何かを入れた形が目標になったところで使えます（∀E）。';
      default: return 'この仮定は、いまの目標 ' + fm(g) + ' にはそのままでは使えません。目標を分ける（導入）と、使える場面が来るかもしれません。';
    }
  }

  function ndLabel(n) { return ndName(n.rule) + (n.dis != null ? sup(n.dis) : ''); }
  // 段の名前の横に、固有変数や入れた項を小さく書く（∀I の a、∀E の t）
  function ndLabelFull(n) {
    const extra = n.eigen != null ? ' <span class="lb-x">' + n.eigen + '</span>' : n.term != null ? ' <span class="lb-x">' + n.term + '</span>' : '';
    return ndLabel(n) + extra;
  }

  function renderND(n, st) {
    const c = el('div', 'pt-concl');
    c.onclick = () => { st.sel = n; st.pending = null; st.hint = null; st.use = null; update(); };
    if (st.sel === n) c.classList.add('sel');
    if (n.rule === 'hyp') {
      const h = n.hyp;
      c.innerHTML = h.label == null ? fm(h.f) : '[' + fm(h.f) + ']' + sup(h.label);
      c.title = h.label == null ? '前提' : '仮定 ' + h.label + '（この番号の規則のところで外れる）';
      return box(null, c);
    }
    c.innerHTML = fm(n.goal);
    if (!n.rule) {
      c.classList.add('open');
      if (!goalStatus(n.ctx.map(h => h.f), n.goal).ok) {
        c.classList.add('bad');
        c.title = 'この目標は、いま使える仮定からは証明できません';
      } else c.title = 'まだ示していない目標。押すと使える規則が出ます';
      return box(null, c);
    }
    return box(n.kids.map(k => renderND(k, st)), c, ndLabelFull(n));
  }

  function ndDo(st, n, rule, arg, plan) {
    if (act(st, () => { ndApply(st, n, rule, arg); if (plan) passPlan(n, plan); })) {
      st.pending = null;
      st.use = null;
      st.sel = ndOpen(n)[0] || ndOpen(st.root)[0] || null;
      setMsg('');
    }
    update();
  }

  function btn(text, title, onclick, cls) {
    const b = el('button', cls || null);
    b.innerHTML = text;
    b.title = title || '';
    b.onclick = onclick;
    return b;
  }
  // 見出しとボタンを 1 行に並べる（見出しを別の行にすると、左の欄が縦に伸びる）
  function group(p, title, buttons, note) {
    if (!buttons.length) return;
    const g = el('div', 'grp');
    g.appendChild(el('div', 'gl', title));
    const d = el('div', 'btns');
    buttons.forEach(b => d.appendChild(b));
    g.appendChild(d);
    p.appendChild(g);
    if (note) p.appendChild(html('div', 'desc', note));
  }

  // 左の欄は「いまの目標と、使える規則」だけにして、スクロールしなくても見えるようにする
  // （2026-12-20 利用者の指摘）。式や項を選ぶ欄は、規則の一覧に足さず、一覧と入れ替えて出す。
  // 規則の説明は、マウスを乗せた規則の分だけを 1 行に出す。
  function descLine(text) { return html('div', 'desc ruledesc' + (text ? '' : ' empty'), text || '規則にマウスを乗せると、ここに説明'); }
  function hoverDesc(b, line, text) {
    // 空のときの「ここに説明」用の飾り（.empty）を外してから書く（付けたままだと、文が横に並んで崩れた。2026-12-22）
    const show = () => { line.classList.remove('empty'); line.innerHTML = text; };
    b.addEventListener('mouseenter', show);
    b.addEventListener('focus', show);
  }
  // 式や項を選ぶ欄（規則の一覧の代わりに出す）
  function argForm(p, title, cands, candHTML, onPick, placeholder, parse, onCancel) {
    const f = el('div', 'argform');
    f.appendChild(html('p', null, title));
    if (cands.length) {
      const d = el('div', 'btns');
      cands.forEach(c => d.appendChild(btn(candHTML(c), '', () => onPick(c))));
      f.appendChild(d);
    }
    const row = el('div', 'row');
    const inp = el('input');
    inp.type = 'text';
    inp.placeholder = placeholder;
    abbrevInput(inp);
    const go = () => { let a; try { a = parse(inp.value); } catch (e) { setMsg(e.message); return; } onPick(a); };
    inp.onkeydown = e => { if (e.key === 'Enter') go(); if (e.key === 'Escape') onCancel(); };
    row.appendChild(inp);
    row.appendChild(btn('使う', '', go));
    f.appendChild(row);
    f.appendChild(btn('← 規則の一覧に戻る', 'Esc', onCancel, 'back'));
    p.appendChild(f);
    setTimeout(() => { if (!cands.length) inp.focus(); }, 0);
  }

  function panelND(st) {
    const p = $('#panel');
    p.innerHTML = '';
    const n = st.sel;
    if (!n) {
      p.appendChild(ndOpen(st.root).length ? el('p', 'muted', '点線の枠の目標を押すと、使える規則が出ます') : doneCard());
      return;
    }
    if (n.rule) {
      p.appendChild(el('h3', null, n.rule === 'hyp' ? '選んだ葉' : '選んだ段'));
      p.appendChild(html('p', 'desc', n.rule === 'hyp'
        ? '仮定 ' + hypText(n.hyp) + ' で閉じています。'
        : '使った規則: ' + ndName(n.rule) + '。' + (ND_DESC[n.rule] || '')));
      p.appendChild(btn('ここから上を消す', '', () => { act(st, () => ndReset(n)); st.sel = n; update(); }));
      return;
    }
    const g = n.goal;
    // 目標の式は右の木に出ているので、左には書かない（2026-12-22 利用者の指摘。長い式で折り返して見にくかった）
    const pr = goalStatus(n.ctx.map(h => h.f), g);
    if (!pr.ok) {
      p.appendChild(el('p', 'warn', pr.classicalOnly
        ? '直観主義論理では、いま使える仮定から証明できません（古典論理なら RAA で証明できます）。「元に戻す」か、直観主義モードを切ってください。'
        : 'いま使える仮定からは証明できません（反例: ' + L.counterText(pr.cm) + '）。「元に戻す」で前の手を戻してください。'));
    }

    // 式や項を選んでいる途中: 規則の一覧の代わりに、選ぶ欄だけを出す
    if (st.pending && st.pending.node === n) {
      const rule = st.pending.rule, isTerm = rule === '∃I';
      const cands = isTerm ? [...termCands(n), L.freshName(nodeNames(n))] : ndCandidates(n, rule);
      argForm(p, '<b>' + ndName(rule) + '</b>: ' + ND_ARGQ[rule](show(g))
        + (cands.length ? (isTerm ? '（最後の候補は、まだ出てこない新しい変数）' : '（下は、仮定の中にある候補）') : ''),
        cands, c => isTerm ? '<span class="m"><i>' + c + '</i></span>' : fm(c),
        a => ndDo(st, n, rule, a),
        isTerm ? 'x に入れる名前（例: a）' : '式を入れる（\\and なども使える）',
        v => isTerm ? v.trim() : L.parseFormula(v),
        () => { st.pending = null; update(); });
      return;
    }

    // 木の上の「使える仮定」を押したとき: その仮定で打てる手だけを出す
    if (st.use && st.use.node === n) {
      const f = st.use.h.f;
      const box_ = el('div', 'argform usebox');
      box_.appendChild(html('p', null, hypText(st.use.h) + ' を使う'));
      const mv = hypMoves(n, f);
      if (mv.length) {
        const d = el('div', 'moves');
        mv.forEach(m => d.appendChild(btn('<b>' + ndName(m.rule) + '</b> ' + m.text, '', () => ndDo(st, n, m.rule, m.arg))));
        box_.appendChild(d);
      } else box_.appendChild(html('p', 'muted', hypWhy(n, f)));
      box_.appendChild(btn('← 規則の一覧に戻る', 'Esc', () => { st.use = null; update(); }, 'back'));
      p.appendChild(box_);
      return;
    }

    // 困ったとき
    const help = el('div', 'btns help');
    help.appendChild(btn('ヒント（次の一手）', '自動証明が使う次の一手を見る', () => { st.hint = { node: n, ...ndHint(n) }; st.hints = (st.hints || 0) + 1; update(); }));
    help.appendChild(btn('この目標の答え', 'この目標から上を、自動で埋める', () => ndAnswer(st, [n])));
    p.appendChild(help);
    if (st.hint && st.hint.node === n) {
      const h = html('div', 'hintbox', st.hint.text);
      const hint = st.hint;
      const row = el('div', 'btns');
      if (hint.rule) row.appendChild(btn('この一手を使う', '', () => ndDo(st, n, hint.rule, hint.arg, hint.plan)));
      row.appendChild(btn('ヒントを閉じる', '', () => { st.hint = null; update(); }));
      h.appendChild(row);
      p.appendChild(h);
    }

    const line = descLine();
    const rb = (rule, text) => {
      const b = btn(text, '', () => {
        if (ND_ARGQ[rule]) { st.pending = { node: n, rule }; st.hint = null; update(); } else ndDo(st, n, rule);
      });
      hoverDesc(b, line, '<b>' + ndName(rule) + '</b>: ' + (ND_DESC[rule] || ''));
      return b;
    };
    if (findHyp(n)) group(p, '閉じる', [rb('hyp', '仮定で閉じる')]);

    const intro = [];
    if (g.t === 'imp') intro.push(rb('→I', '→I'));
    if (g.t === 'and') intro.push(rb('∧I', '∧I'));
    if (g.t === 'or') intro.push(rb('∨I左', '∨I（左を示す）'), rb('∨I右', '∨I（右を示す）'));
    if (g.t === 'not') intro.push(rb('¬I', '¬I'));
    if (g.t === 'all') intro.push(rb('∀I', '∀I'));
    if (g.t === 'ex') intro.push(rb('∃I', '∃I（x に入れるものを選ぶ）'));
    group(p, '導入', intro);

    const elim = [rb('∧E', '∧E'), rb('→E', '→E'), rb('∨E', '∨E')];
    if (g.t === 'bot') elim.push(rb('¬E', '¬E'));
    // 一階述語論理の式のときだけ、∀E ∃E を出す
    if ([g, ...n.ctx.map(h => h.f)].some(L.isFOL)) elim.push(rb('∀E', '∀E'), rb('∃E', '∃E'));
    group(p, '除去', elim);

    const other = [];
    if (g.t !== 'bot') other.push(rb('⊥E', '⊥E（矛盾から）'));
    if (g.t !== 'bot' && !intu()) other.push(rb('RAA', 'RAA（背理法）'));
    group(p, 'そのほか', other);
    // ヒントを開いているときは、説明の行は出さない（ヒントが説明の代わり。欄を伸ばさない）
    if (!(st.hint && st.hint.node === n)) p.appendChild(line);

    const fits = st.parts.filter(pt => L.eq(pt.goal, g));
    if (fits.length) {
      const bs = fits.map(pt => {
        const b = btn('部品 ' + (st.parts.indexOf(pt) + 1) + '（' + fm(pt.goal) + '）', '',
          () => { if (act(st, () => fitPart(st, n, pt))) { st.sel = ndOpen(st.root)[0] || null; setMsg(''); } update(); });
        hoverDesc(b, line, '結論がこの目標と同じ部品を、ここにはめ込む。部品の外れていない仮定は、この目標で使える仮定になければならない。');
        return b;
      });
      group(p, '部品', bs);
    }
    // 仮定を部品置き場へ（たまにしか使わないので畳んでおく）
    if (n.ctx.length) {
      const det = el('details', 'more');
      det.appendChild(el('summary', null, '仮定を部品置き場に置く'));
      const d = el('div', 'btns small');
      n.ctx.forEach(h => d.appendChild(btn(hypText(h), 'この仮定を部品置き場に置く（前向きに組むのに使う）',
        () => { act(st, () => addPart(st, hypLeaf({ label: h.label, f: h.f }))); update(); })));
      det.appendChild(d);
      p.appendChild(det);
    }
  }

  // =====================================================================
  // 部品置き場（前向きに組む）。2026-12-20 に利用者の「部品からも考えられる」を受けて足した。
  // 部品は自然演繹の木（節の形は目標の木と同じ。ctx は、はめ込むときに付ける）。
  // 使った部品は新しい部品の中に入る。st.psel = 選んだ部品の id（選んだ順）
  // =====================================================================
  function hypLeaf(h) { return { id: ++uid, goal: h.f, ctx: null, rule: 'hyp', kids: [], hyp: h, dis: null }; }
  function addPart(st, part) { st.parts.push(part); st.psel = [part.id]; }
  const partById = (st, id) => st.parts.find(p => p.id === id);
  // まだ外れていない仮定の葉（前提は数えない）
  function openHyps(n, dis = new Set(), acc = []) {
    if (n.rule === 'hyp') {
      if (n.hyp.label != null && !dis.has(n.hyp.label)) acc.push(n);
      return acc;
    }
    const d2 = n.dis != null ? new Set([...dis, ...String(n.dis).split(',').map(Number)]) : dis;
    n.kids.forEach(k => openHyps(k, d2, acc));
    return acc;
  }
  // 部品 P の中の、式 f の仮定をまとめて外す。外す番号を返す（無ければ新しい番号＝空の仮定外し）
  function discharge(st, P, f) {
    const leaves = openHyps(P).filter(l => L.eq(l.hyp.f, f));
    if (!leaves.length) return st.next++;
    const label = leaves[0].hyp.label;
    leaves.forEach(l => { l.hyp.label = label; });
    return label;
  }
  function makePart(st, rule, f, kids, dis) {
    const n = { id: ++uid, goal: f, ctx: null, rule, kids, hyp: null, dis: dis == null ? null : dis };
    st.parts = st.parts.filter(p => !kids.includes(p));
    st.parts.push(n);
    st.psel = [n.id];
    return n;
  }

  // 選んだ部品に使える規則。{label, ask?, run(arg)}。ask = 'formula'（式を打つ）/ 'discharge'（外す仮定を選ぶ）
  function partRules(st, ps) {
    const R = [];
    const g = ps.map(p => p.goal);
    if (ps.length === 1) {
      const [P] = ps, f = g[0];
      if (f.t === 'and') {
        R.push({ label: '∧E → ' + fm(f.a), run: () => makePart(st, '∧E', f.a, [P]) });
        R.push({ label: '∧E → ' + fm(f.b), run: () => makePart(st, '∧E', f.b, [P]) });
      }
      R.push({ label: '∨I（' + fm(f) + ' ∨ ?）', ask: 'formula', q: '右に足す式', run: x => makePart(st, '∨I左', L.Or(f, x), [P]) });
      R.push({ label: '∨I（? ∨ ' + fm(f) + '）', ask: 'formula', q: '左に足す式', run: x => makePart(st, '∨I右', L.Or(x, f), [P]) });
      R.push({ label: '→I（? → ' + fm(f) + '）', ask: 'discharge', q: '外す仮定（→ の左になる）',
        run: x => { const lb = discharge(st, P, x); return makePart(st, '→I', L.Imp(x, f), [P], lb); } });
      if (f.t === 'bot') {
        R.push({ label: '¬I（¬?）', ask: 'discharge', q: '外す仮定 A（¬A ができる）',
          run: x => { const lb = discharge(st, P, x); return makePart(st, '¬I', L.Not(x), [P], lb); } });
        if (!intu()) R.push({ label: 'RAA', ask: 'discharge', neg: true, q: '外す仮定 ¬A（A ができる）。式は ¬A で入れる',
          run: x => {
            if (x.t !== 'not') throw new Error('RAA で外す仮定は「¬A」の形です');
            const lb = discharge(st, P, x); return makePart(st, 'RAA', x.a, [P], lb);
          } });
        R.push({ label: '⊥E（⊥ から ?）', ask: 'formula', q: '出す式', run: x => makePart(st, '⊥E', x, [P]) });
      }
    }
    if (ps.length === 2) {
      const [P, Q] = ps;
      R.push({ label: '∧I → ' + fm(L.And(g[0], g[1])), run: () => makePart(st, '∧I', L.And(g[0], g[1]), [P, Q]) });
      R.push({ label: '∧I → ' + fm(L.And(g[1], g[0])), run: () => makePart(st, '∧I', L.And(g[1], g[0]), [Q, P]) });
      [[P, Q], [Q, P]].forEach(([A, B]) => {
        if (A.goal.t === 'imp' && L.eq(A.goal.a, B.goal))
          R.push({ label: '→E → ' + fm(A.goal.b), run: () => makePart(st, '→E', A.goal.b, [A, B]) });
        if (A.goal.t === 'not' && L.eq(A.goal.a, B.goal))
          R.push({ label: '¬E → ⊥', run: () => makePart(st, '¬E', L.Bot, [A, B]) });
      });
    }
    if (ps.length === 3) {
      // 場合分けに使う X ∨ Y は、残りの 2 つの結論が同じになるものを選ぶ（両方の枝も ∨ のことがある）
      ps.filter(p => p.goal.t === 'or').forEach(D => {
        const rest = ps.filter(p => p !== D);
        if (!L.eq(rest[0].goal, rest[1].goal)) return;
        const X = D.goal.a, Y = D.goal.b;
        const hasOpen = (P, f) => openHyps(P).some(l => L.eq(l.hyp.f, f));
        let [E1, E2] = rest;
        if (!hasOpen(E1, X) && hasOpen(E2, X)) [E1, E2] = [E2, E1];
        R.push({ label: '∨E（' + fm(D.goal) + ' で場合分け）→ ' + fm(E1.goal), run: () => {
          const a = discharge(st, E1, X), b = discharge(st, E2, Y);
          return makePart(st, '∨E', E1.goal, [D, E1, E2], a + ',' + b);
        } });
      });
    }
    return R;
  }

  // 部品を、目標の木の目標 n にはめ込む
  function fitPart(st, n, part) {
    if (!L.eq(part.goal, n.goal)) throw new Error('部品の結論が、目標と違います');
    for (const leaf of openHyps(part)) {
      const h = [...n.ctx].reverse().find(c => L.eq(c.f, leaf.hyp.f));
      if (!h) throw new Error('部品の仮定 [' + show(leaf.hyp.f) + ']' + leaf.hyp.label + ' は、この目標では使えません（まだ仮定していない）');
      leaf.hyp = h;
    }
    const hypFor = (sub, label, f) => {
      const found = (function find(x) {
        if (x.rule === 'hyp') return x.hyp.label === label ? x.hyp : null;
        for (const k of x.kids) { const r = find(k); if (r) return r; }
        return null;
      })(sub);
      return found || { label, f };
    };
    const setCtx = (x, ctx) => {
      x.ctx = ctx;
      if (x.rule === 'hyp') return;
      if (x.rule === '→I' || x.rule === '¬I') setCtx(x.kids[0], [...ctx, hypFor(x.kids[0], x.dis, x.goal.a)]);
      else if (x.rule === 'RAA') setCtx(x.kids[0], [...ctx, hypFor(x.kids[0], x.dis, L.Not(x.goal))]);
      else if (x.rule === '∨E') {
        const [a, b] = String(x.dis).split(',').map(Number), m = x.kids[0].goal;
        setCtx(x.kids[0], ctx);
        setCtx(x.kids[1], [...ctx, hypFor(x.kids[1], a, m.a)]);
        setCtx(x.kids[2], [...ctx, hypFor(x.kids[2], b, m.b)]);
      } else x.kids.forEach(k => setCtx(k, ctx));
    };
    setCtx(part, n.ctx);
    n.rule = part.rule; n.kids = part.kids; n.hyp = part.hyp; n.dis = part.dis; n.plan = null;
    st.parts = st.parts.filter(p => p !== part);
    st.psel = st.psel.filter(id => id !== part.id);
  }

  function renderPartTree(n) {
    const c = el('div', 'pt-concl');
    if (n.rule === 'hyp') {
      const h = n.hyp;
      c.innerHTML = h.label == null ? fm(h.f) : '[' + fm(h.f) + ']' + sup(h.label);
      return box(null, c);
    }
    c.innerHTML = fm(n.goal);
    return box(n.kids.map(renderPartTree), c, ndLabel(n));
  }

  function renderParts(st) {
    const sec = $('#parts');
    // 木ができあがっていて部品も無いなら、部品置き場は出さない（使う場面が無い）
    sec.hidden = S.mode !== 'nd' || !st || (!ndOpen(st.root).length && !(st.parts && st.parts.length));
    if (sec.hidden) return;
    sec.innerHTML = '';
    const head = el('div', 'parts-head');
    head.appendChild(el('h3', null, '部品置き場'));
    head.appendChild(el('span', 'sub', '上から下へ、前向きに組む'));
    sec.appendChild(head);
    // 部品がまだ無いときだけ、使い方を 3 つの段で見せる（並びに意味があるので番号を付ける）
    if (!(st.parts && st.parts.length)) {
      const steps = el('ol', 'steps');
      [['仮定を置く', '下の欄に式を入れる'], ['規則で伸ばす', '部品を選んで、左の規則を押す'], ['目標にはめる', '結論が同じ目標を選ぶと、左に出る']]
        .forEach(([t, d]) => { const li = el('li'); li.appendChild(el('b', null, t)); li.appendChild(el('span', null, d)); steps.appendChild(li); });
      sec.appendChild(steps);
    }

    // 置く
    const row = el('div', 'row parts-add');
    const inp = el('input');
    inp.type = 'text';
    inp.placeholder = '仮定にする式';
    abbrevInput(inp);
    const put = () => {
      let f;
      try { f = L.parseFormula(inp.value); } catch (e) { setMsg(e.message); update(); return; }
      act(st, () => addPart(st, hypLeaf({ label: st.next++, f })));
      setMsg('');
      update();
    };
    inp.onkeydown = e => { if (e.key === 'Enter') put(); };
    row.appendChild(inp);
    row.appendChild(btn('仮定を置く', '番号付きの仮定 [A] を部品として置く。あとで →I などで外す', put));
    st.root.ctx.forEach(h => row.appendChild(btn('前提 ' + fm(h.f) + ' を置く', '', () => {
      act(st, () => addPart(st, hypLeaf(h)));
      update();
    })));
    sec.appendChild(row);

    if (!st.parts.length) return;
    st.psel = st.psel.filter(id => partById(st, id));
    const list = el('div', 'parts-list');
    st.parts.forEach((pt, i) => {
      const w = el('div', 'part');
      const k = st.psel.indexOf(pt.id);
      if (k >= 0) w.classList.add('on');
      w.appendChild(el('div', 'part-no', '部品 ' + (i + 1) + (k >= 0 ? '（選んだ ' + (k + 1) + ' 番目）' : '')));
      w.appendChild(renderPartTree(pt));
      const oh = openHyps(pt);
      if (oh.length) w.appendChild(html('div', 'part-hyps', '外れていない仮定: '
        + L.uniq(oh.map(l => l.hyp.f)).map(f => fm(f)).join(', ')));
      w.onclick = () => {
        st.psel = k >= 0 ? st.psel.filter(id => id !== pt.id) : [...st.psel, pt.id];
        st.ppending = null;
        update();
      };
      list.appendChild(w);
    });
    sec.appendChild(list);

    const ps = st.psel.map(id => partById(st, id));
    const tools = el('div', 'parts-tools');
    if (!ps.length) tools.appendChild(el('span', 'muted', '部品を押して選ぶと、使える規則が出る（2 つ・3 つ選ぶ規則もある）。'));
    else {
      tools.appendChild(el('span', 'muted', '選んだ部品で使える規則: '));
      const rules = partRules(st, ps);
      if (!rules.length) tools.appendChild(el('span', 'muted', 'なし'));
      rules.forEach((r, i) => tools.appendChild(btn(r.label, '', () => {
        if (r.ask) { st.ppending = { i, sig: st.psel.join(',') }; update(); return; }
        act(st, () => r.run());
        setMsg('');
        update();
      })));
      tools.appendChild(btn('選んだ部品を消す', '', () => {
        act(st, () => { st.parts = st.parts.filter(p => !ps.includes(p)); st.psel = []; });
        update();
      }, 'danger'));
    }
    sec.appendChild(tools);

    const pend = st.ppending;
    if (pend && pend.sig === st.psel.join(',')) {
      const r = partRules(st, ps)[pend.i];
      if (!r) { st.ppending = null; return; }
      const f = el('div', 'argform');
      f.appendChild(html('p', null, r.label + ': ' + r.q));
      const runWith = x => {
        if (act(st, () => r.run(x))) { st.ppending = null; setMsg(''); }
        update();
      };
      if (r.ask === 'discharge') {
        const forms = L.uniq(openHyps(ps[0]).map(l => l.hyp.f)).filter(x => !r.neg || x.t === 'not');
        if (forms.length) {
          f.appendChild(el('div', 'muted', '部品の中の、外れていない仮定:'));
          const d = el('div', 'btns');
          forms.forEach(x => d.appendChild(btn('[' + fm(x) + '] を外す', '', () => runWith(x))));
          f.appendChild(d);
        }
        f.appendChild(el('div', 'muted', '仮定に無い式を打つと、何も外さずに使う（空の仮定外し）。'));
      }
      const row2 = el('div', 'row');
      const inp2 = el('input');
      inp2.type = 'text';
      inp2.placeholder = '式を入れる';
      abbrevInput(inp2);
      const go = () => {
        let x;
        try { x = L.parseFormula(inp2.value); } catch (e) { setMsg(e.message); update(); return; }
        runWith(x);
      };
      inp2.onkeydown = e => { if (e.key === 'Enter') go(); };
      row2.appendChild(inp2);
      row2.appendChild(btn('使う', '', go));
      row2.appendChild(btn('やめる', '', () => { st.ppending = null; update(); }));
      f.appendChild(row2);
      sec.appendChild(f);
      if (r.ask === 'formula') setTimeout(() => inp2.focus(), 0);
    }
  }

  // 解説: 根（示したいこと）から順に、何をしたかを言葉にする
  function ndExplainText(n) {
    const g = n.goal, k = n.kids;
    const lab = i => { const ls = String(n.dis).split(','); return '仮定 ' + ls[i]; };
    switch (n.rule) {
      case null: return fm(g) + ' はまだ示していない。';
      case 'hyp': return fm(g) + ' は' + (n.hyp.label == null ? '前提' : '仮定 ' + n.hyp.label + ' ') + 'にある。';
      case '→I': return fm(g) + ' を示す。<b>→I</b>: ' + fm(g.a) + ' を仮定して（' + lab(0) + '）、' + fm(g.b) + ' を示せばよい。';
      case '¬I': return fm(g) + ' を示す。<b>¬I</b>: ' + fm(g.a) + ' を仮定して（' + lab(0) + '）、矛盾 ⊥ を導けばよい。';
      case '∧I': return fm(g) + ' を示す。<b>∧I</b>: ' + fm(g.a) + ' と ' + fm(g.b) + ' を別々に示す。';
      case '∨I左': return fm(g) + ' を示す。<b>∨I</b>: 左の ' + fm(g.a) + ' を示せばよい。';
      case '∨I右': return fm(g) + ' を示す。<b>∨I</b>: 右の ' + fm(g.b) + ' を示せばよい。';
      case '∧E': return fm(g) + ' は、' + fm(k[0].goal) + ' から取り出す（<b>∧E</b>）。';
      case '→E': return fm(g) + ' は、' + fm(k[0].goal) + ' と ' + fm(k[1].goal) + ' から言える（<b>→E</b>）。両方を示す。';
      case '∨E': return fm(g) + ' を、' + fm(k[0].goal) + ' で場合分けして示す（<b>∨E</b>）。'
        + fm(k[0].goal.a) + ' の場合（' + lab(0) + '）も、' + fm(k[0].goal.b) + ' の場合（' + lab(1) + '）も、' + fm(g) + ' が言えればよい。';
      case '¬E': return '矛盾 ⊥ は、' + fm(k[0].goal) + ' と ' + fm(k[1].goal) + ' が両方言えることから出る（<b>¬E</b>）。';
      case '⊥E': return fm(g) + ' は、矛盾 ⊥ から言える（<b>⊥E</b>。矛盾からは何でも言える）。';
      case 'RAA': return fm(g) + ' を背理法で示す（<b>RAA</b>）。' + fm(L.Not(g)) + ' を仮定して（' + lab(0) + '）、矛盾 ⊥ を導く。';
      case '∀I': return fm(g) + ' を示す。<b>∀I</b>: まだどこにも出てこない変数 ' + n.eigen + ' で、' + fm(k[0].goal) + ' を示せばよい。';
      case '∀E': return fm(g) + ' は、' + fm(k[0].goal) + ' の ' + k[0].goal.v + ' に ' + n.term + ' を入れたもの（<b>∀E</b>）。';
      case '∃I': return fm(g) + ' を示す。<b>∃I</b>: ' + g.v + ' に ' + n.term + ' を入れた ' + fm(k[0].goal) + ' を示せばよい。';
      case '∃E': return fm(g) + ' を、' + fm(k[0].goal) + ' を使って示す（<b>∃E</b>）。そういう変数を ' + n.eigen + ' として、'
        + fm(L.inst(k[0].goal, n.eigen)) + ' を仮定し（' + lab(0) + '）、' + fm(g) + ' を示す。';
    }
    return '';
  }

  function texF(s) {
    return s.replace(/∧/g, '\\land ').replace(/∨/g, '\\lor ').replace(/→/g, '\\to ')
      .replace(/¬/g, '\\lnot ').replace(/⊥/g, '\\bot ').replace(/⊢/g, '\\vdash ')
      .replace(/∀/g, '\\forall ').replace(/∃/g, '\\exists ');
  }
  const INF = ['\\UnaryInfC', '\\UnaryInfC', '\\BinaryInfC', '\\TrinaryInfC'];
  function ndTex(n) {
    if (n.rule === 'hyp') {
      const t = texF(show(n.hyp.f));
      return '\\AxiomC{$' + (n.hyp.label == null ? t : '[' + t + ']^{' + n.hyp.label + '}') + '$}';
    }
    if (!n.rule) return '\\AxiomC{$' + texF(show(n.goal)) + '$}';
    return n.kids.map(ndTex).join('\n') + '\n\\RightLabel{\\scriptsize $' + texF(ndName(n.rule))
      + (n.dis != null ? '^{' + n.dis + '}' : '') + '$}\n'
      + INF[n.kids.length] + '{$' + texF(show(n.goal)) + '$}';
  }

  // =====================================================================
  // シーケント計算（G3c）
  // 節: {id, L, R, rule, prin:{side,i}, kids, fail}
  // =====================================================================
  function seqNode(Ls, Rs) { return { id: ++uid, L: Ls, R: Rs, rule: null, kids: [], fail: false }; }
  function seqNew(text) {
    const q = L.parseSequent(text);
    const st = { text, root: seqNode(q.L, q.R), sel: null, hint: null, undo: [], redo: [] };
    st.sel = st.root;
    markStuck(st.root);
    return st;
  }
  const seqIsOpen = n => !n.rule && !n.fail;
  function seqOpen(n, acc = []) {
    if (seqIsOpen(n)) acc.push(n);
    n.kids.forEach(k => seqOpen(k, acc));
    return acc;
  }
  function seqFails(n, acc = []) {
    if (n.fail) acc.push(n);
    n.kids.forEach(k => seqFails(k, acc));
    return acc;
  }
  function seqReset(n) { n.rule = null; n.kids = []; n.prin = null; n.fail = false; n.cut = false; n.eigen = null; n.term = null; }
  function seqHTML(Ls, Rs) {
    return Ls.map(fm).join(', ') + (Ls.length ? ' ⊢ ' : '⊢ ') + Rs.map(fm).join(', ');
  }
  // もう分解できる式が無く、閉じることもできない葉は、閉じられない葉（×）にする
  function markStuck(root) {
    seqOpen(root).forEach(o => {
      if (!L.closeRule(o.L, o.R) && ![...o.L, ...o.R].some(f => CONN[f.t])) o.fail = true;
    });
  }
  function seqAfter(st, n) {
    markStuck(st.root);
    st.sel = seqOpen(n)[0] || seqOpen(st.root)[0] || null;
    setMsg('');
    update();
  }
  // t = ∀L ∃R で入れる項。無ければ、項を聞く欄を出す
  function seqApply(st, n, side, i, t) {
    const f = (side === 'L' ? n.L : n.R)[i];
    if (t == null && ((side === 'L' && f.t === 'all') || (side === 'R' && f.t === 'ex'))) {
      st.sel = n; st.pendingTerm = { node: n, side, i }; st.hint = null;
      update();
      return;
    }
    if (t != null && !TERM_RE.test(t)) { setMsg('x に入れるものは、a や c1 のような名前にしてください'); update(); return; }
    const ok = act(st, () => {
      const d = L.decompose(n.L, n.R, side, i, t);
      if (!d) throw new Error('これ以上ばらせない式なので、規則は使えません');
      n.rule = d.rule;
      n.prin = { side, i };
      n.eigen = d.eigen == null ? null : d.eigen;
      n.term = d.term == null ? null : d.term;
      n.kids = d.kids.map(([l, r]) => seqNode(l, r));
    });
    st.pendingTerm = null;
    if (ok) seqAfter(st, n); else update();
  }
  function seqClose(st, n, rule) {
    act(st, () => { n.rule = rule; n.kids = []; });
    seqAfter(st, n);
  }
  function adopt(n, t) {
    n.rule = t.rule; n.prin = t.prin || null; n.fail = !!t.fail; n.cut = !!t.cut;
    n.eigen = t.eigen == null ? null : t.eigen; n.term = t.term == null ? null : t.term;
    n.kids = t.kids.map(k => { const c = seqNode(k.L, k.R); adopt(c, k); return c; });
  }
  function seqAuto(st, nodes) {
    st.usedAnswer = true;
    if (act(st, () => nodes.forEach(n => adopt(n, L.auto(n.L, n.R))))) {
      st.sel = null;
      setMsg('');
      S.explain = true;
    }
    update();
  }
  function seqHint(n) {
    if (L.canAx(n.L, n.R)) return { text: '左と右に同じ式があります。「公理 Ax で閉じる」。', close: 'Ax' };
    if (L.canBotL(n.L)) return { text: '左に ⊥ があります。「⊥L で閉じる」。', close: '⊥L' };
    const t = L.auto(n.L, n.R);
    if (!t.rule) return { text: t.cut ? '自動では、この枝を閉じる手を探しきれませんでした。' : 'もう分解できる式がなく、閉じられません。この枝が反例になります。' };
    const f = (t.prin.side === 'L' ? n.L : n.R)[t.prin.i];
    const branching = t.kids.length > 1;
    return {
      text: (t.prin.side === 'L' ? '左' : '右') + 'の ' + fm(f) + ' に <b>' + t.rule + '</b> を使います。'
        + (t.term != null ? 'x には ' + t.term + ' を入れます。'
          : t.eigen != null ? '（新しい変数 ' + t.eigen + ' を使う）'
          : branching ? '（枝分かれしない規則が残っていないので、ここで枝分かれします）'
          : '（枝分かれしない規則を先に使うと、木が小さくなります）'),
      prin: t.prin, term: t.term,
    };
  }

  function renderSeq(n, st) {
    const c = el('div', 'pt-concl');
    const open = seqIsOpen(n);
    const add = (f, side, i) => {
      const s = html('span', 'fm', fm(f));
      if (n.prin && n.prin.side === side && n.prin.i === i) s.classList.add('prin');
      if (open && CONN[f.t]) {
        s.classList.add('click');
        s.title = CONN[f.t] + side + ' を使う';
        s.onclick = e => { e.stopPropagation(); seqApply(st, n, side, i); };
      }
      c.appendChild(s);
    };
    n.L.forEach((f, i) => { if (i) c.appendChild(document.createTextNode(', ')); add(f, 'L', i); });
    c.appendChild(html('span', 'm', n.L.length ? '&nbsp;⊢ ' : '⊢ '));
    n.R.forEach((f, i) => { if (i) c.appendChild(document.createTextNode(', ')); add(f, 'R', i); });
    c.onclick = () => { st.sel = n; st.hint = null; update(); };
    if (open) { c.classList.add('open'); c.title = 'まだ閉じていない。下線の式を押すと、その式の規則を使う'; }
    if (n.fail) { c.classList.add('bad', 'fail'); c.title = '公理で閉じられない葉（反例になる）'; }
    if (st.sel === n) c.classList.add('sel');
    if (n.fail && n.cut) { c.classList.remove('bad', 'fail'); c.classList.add('cut'); c.title = '自動では探しきれなかった葉（証明できないとは限らない）'; }
    if (!n.rule) return box(null, c);
    const extra = n.eigen != null ? ' <span class="lb-x">' + n.eigen + '</span>' : n.term != null ? ' <span class="lb-x">' + n.term + '</span>' : '';
    return box(n.kids.map(k => renderSeq(k, st)), c, n.rule + extra);
  }

  function panelSeq(st) {
    const p = $('#panel');
    p.innerHTML = '';
    const n = st.sel;
    if (!n) {
      p.appendChild(seqOpen(st.root).length ? el('p', 'muted', '点線の枠を押すと、使える規則が出ます。下線の式を押してもよい') : doneCard());
      return;
    }
    p.appendChild(el('h3', null, n.rule ? '選んだ段' : n.fail ? '閉じられない葉' : 'まだ閉じていないシーケント'));
    if (n.rule || n.fail) {
      if (n.rule) p.appendChild(el('p', 'desc', '使った規則: ' + n.rule + '。' + (SEQ_DESC[n.rule] || '')));
      if (n.fail) {
        p.appendChild(el('p', 'warn', n.cut ? '自動では、ここを閉じる手を探しきれませんでした（証明できないとは限らない）。'
          : 'どの式もこれ以上ばらせず、左右に同じ式も無いので閉じられません。反例: '
          + L.counterText(L.counterModel(n)) + '（左の式が全部真で、右の式が全部偽になる）。'));
      }
      p.appendChild(btn('ここから上を消す', '', () => { act(st, () => seqReset(n)); st.sel = n; setMsg(''); update(); }));
      return;
    }

    // ∀L ∃R の項を選んでいる途中: 規則の一覧の代わりに、選ぶ欄だけを出す
    const pt = st.pendingTerm;
    if (pt && pt.node === n) {
      const f = (pt.side === 'L' ? n.L : n.R)[pt.i];
      const u = new Set(), names = new Set();
      [...n.L, ...n.R].forEach(g => { L.freeVars(g, [], u); L.allNames(g, names); });
      argForm(p, '<b>' + CONN[f.t] + pt.side + '</b>: ' + fm(f) + ' の ' + f.v + ' に入れるものを選ぶか入れる。元の式は残るので、あとで別のものでも使える。（最後の候補は、まだ出てこない新しい名前）',
        [...[...u].sort(), L.freshName(names)], t => '<span class="m"><i>' + t + '</i></span>',
        t => seqApply(st, n, pt.side, pt.i, t), 'x に入れる名前（例: a）', v => v.trim(),
        () => { st.pendingTerm = null; update(); });
      return;
    }

    const help = el('div', 'btns help');
    help.appendChild(btn('ヒント（次の一手）', '', () => { st.hint = { node: n, ...seqHint(n) }; st.hints = (st.hints || 0) + 1; update(); }));
    help.appendChild(btn('この枝の答え', 'この枝を自動で埋める', () => seqAuto(st, [n])));
    p.appendChild(help);
    if (st.hint && st.hint.node === n) {
      const h = html('div', 'hintbox', st.hint.text);
      const hint = st.hint;
      const row = el('div', 'btns');
      if (hint.close || hint.prin) row.appendChild(btn('この一手を使う', '', () => hint.close ? seqClose(st, n, hint.close) : seqApply(st, n, hint.prin.side, hint.prin.i, hint.term)));
      row.appendChild(btn('ヒントを閉じる', '', () => { st.hint = null; update(); }));
      h.appendChild(row);
      p.appendChild(h);
    }
    const line = descLine();
    const close = [];
    const sb = (text, desc, fn) => { const b = btn(text, '', fn); hoverDesc(b, line, desc); return b; };
    if (L.canAx(n.L, n.R)) close.push(sb('公理 Ax で閉じる', '<b>Ax</b>: ' + SEQ_DESC.Ax, () => seqClose(st, n, 'Ax')));
    if (L.canBotL(n.L)) close.push(sb('⊥L で閉じる', '<b>⊥L</b>: ' + SEQ_DESC['⊥L'], () => seqClose(st, n, '⊥L')));
    group(p, '閉じる', close);
    const dec = [];
    ['L', 'R'].forEach(side => (side === 'L' ? n.L : n.R).forEach((f, i) => {
      if (!CONN[f.t]) return;
      const rule = CONN[f.t] + side;
      dec.push(sb((side === 'L' ? '左 ' : '右 ') + fm(f) + ' に ' + rule, '<b>' + rule + '</b>: ' + SEQ_DESC[rule], () => seqApply(st, n, side, i)));
    }));
    group(p, '分解', dec);
    if (!(st.hint && st.hint.node === n)) p.appendChild(line);
    if (!close.length && !dec.length) {
      p.appendChild(el('p', 'warn', 'これ以上ばらせる式が無く、左右に同じ式もありません。この枝は閉じられません（反例: '
        + L.counterText(L.counterModel(n)) + '）。'));
    }
  }

  function seqExplainText(n) {
    const s = seqHTML(n.L, n.R);
    if (n.fail && n.cut) return s + ': 自動では、ここを閉じる手を探しきれなかった（∀L ∃R を使う回数の上限）。';
    if (n.fail) return s + ': もう分解できず、左右に同じ式も無いので閉じられない。反例: ' + L.counterText(L.counterModel(n)) + '。';
    if (!n.rule) return s + ': まだ閉じていない。';
    if (n.rule === 'Ax') {
      const f = n.L.find(a => n.R.some(b => L.eq(a, b)));
      return s + ': 左右に同じ ' + fm(f) + ' があるので閉じる（<b>Ax</b>）。';
    }
    if (n.rule === '⊥L') return s + ': 左に ⊥ があるので閉じる（<b>⊥L</b>）。';
    const f = (n.prin.side === 'L' ? n.L : n.R)[n.prin.i];
    return s + ': ' + (n.prin.side === 'L' ? '左' : '右') + 'の ' + fm(f) + ' に <b>' + n.rule + '</b>'
      + (n.term != null ? '（' + n.term + ' を入れた）' : n.eigen != null ? '（新しい変数 ' + n.eigen + '）' : '') + '。' + SEQ_DESC[n.rule];
  }

  function seqTex(n) {
    const s = '$' + texF(n.L.map(show).join(', ') + (n.L.length ? ' ⊢ ' : '⊢ ') + n.R.map(show).join(', ')) + '$';
    if (!n.rule) return '\\AxiomC{' + s + '}';
    const ks = n.kids.length ? n.kids.map(seqTex).join('\n') : '\\AxiomC{}';
    return ks + '\n\\RightLabel{\\scriptsize $' + texF(n.rule) + '$}\n' + INF[n.kids.length] + '{' + s + '}';
  }

  // ---- 問題集と記録（ブラウザの localStorage に置く） ----
  const REC_KEY = 'proof_tree.records.v1';
  function loadRec() { try { return JSON.parse(localStorage.getItem(REC_KEY)) || {}; } catch (e) { return {}; } }
  function saveRec(r) { try { localStorage.setItem(REC_KEY, JSON.stringify(r)); } catch (e) { /* 置けなくても動く */ } }
  function recKey(mode, text) {
    try { const q = L.parseSequent(text); return mode + '|' + q.L.map(L.key).join(',') + '⊢' + q.R.map(L.key).join(','); }
    catch (e) { return null; }
  }
  // kind: 'proved'（証明木が完成）/ 'counter'（閉じられない葉＝反例を見つけた）
  function record(st, kind) {
    if (st.recorded) return;
    st.recorded = true;
    const k = recKey(S.mode, st.text);
    if (!k) return;
    const all = loadRec(), old = all[k] || {};
    const self = !st.usedAnswer;
    const r = {
      kind, self: old.self || self,
      best: self ? Math.min(old.best || Infinity, st.moves || 0) : old.best,
      hints: self ? Math.min(old.hints == null ? Infinity : old.hints, st.hints || 0) : old.hints,
      date: new Date().toISOString().slice(0, 10),
    };
    if (r.best === Infinity) delete r.best;
    if (r.hints === Infinity) delete r.hints;
    all[k] = r;
    saveRec(all);
  }
  function renderProblems() {
    const box = $('#problem-list');
    if (!box || !window.PROBLEMS) return;
    const rec = loadRec();
    box.innerHTML = '';
    const mark = (mode, text) => {
      const r = rec[recKey(mode, text)];
      if (!r) return '<span class="mk none">・</span>';
      if (r.self) return '<span class="mk ok" title="自分で' + (r.kind === 'counter' ? '反例を見つけた' : '解いた') + '（手数 ' + r.best + '、ヒント ' + r.hints + ' 回）">✓</span>';
      return '<span class="mk seen" title="答えを見た">△</span>';
    };
    let solved = 0, total = 0;
    window.PROBLEMS.forEach(lv => {
      box.appendChild(el('div', 'lv', lv.level));
      lv.items.forEach(([text, kind]) => {
        total++;
        const nd = kind === 'x' ? '<span class="mk none">－</span>' : mark('nd', text);
        const sq = mark('seq', text);
        if ((rec[recKey('nd', text)] || {}).self || (rec[recKey('seq', text)] || {}).self) solved++;
        // 前提のある問題（⊢ を含む）は、そのまま文字で出す
        const body = text.includes('⊢') ? '<span class="m">' + texHTML(text) + '</span>' : fm(L.parseFormula(text));
        const row = html('div', 'prob', '<span class="marks" title="左: 自然演繹、右: シーケント計算">' + nd + sq + '</span>' + body);
        row.title = kind === 'c' ? '古典論理でだけ証明できる' : kind === 'x' ? '証明できない（シーケント計算で反例を探す）' : '直観主義論理でも証明できる';
        row.onclick = () => {
          closePops();
          if (S.mode === 'guide') S.mode = kind === 'x' ? 'seq' : 'nd';
          $('#formula').value = text;
          start();
        };
        box.appendChild(row);
      });
    });
    $('#problem-count').textContent = solved + '/' + total;
    $('#problem-count').title = '自分で解いた問題の数 / 全部の問題の数';
  }

  // ---- 見比べる（同じ式の、自然演繹とシーケント計算の自動の木を並べる） ----
  // 自然演繹の導入規則 ↔ シーケント計算の右の規則、除去規則 ↔ 左の規則
  const PAIRS = [
    ['→', '→I', '→R'], ['→', '→E', '→L'], ['∧', '∧I', '∧R'], ['∧', '∧E', '∧L'],
    ['∨', '∨I', '∨R'], ['∨', '∨E', '∨L'], ['¬', '¬I', '¬R'], ['¬', '¬E', '¬L'],
    ['⊥', '⊥E', '⊥L'], ['∀', '∀I', '∀R'], ['∀', '∀E', '∀L'], ['∃', '∃I', '∃R'], ['∃', '∃E', '∃L'],
    ['ax', '仮定（葉）', 'Ax'],
  ];
  const PAIR_OF = {};
  PAIRS.forEach(([c, a, b], i) => { PAIR_OF[a] = i; PAIR_OF[b] = i; });
  PAIR_OF['仮定'] = PAIR_OF['仮定（葉）'];
  const CONN_CLS = { '→': 'c-imp', '∧': 'c-and', '∨': 'c-or', '¬': 'c-not', '⊥': 'c-bot', '∀': 'c-all', '∃': 'c-ex', 'ax': 'c-ax' };

  function cmpNew(text) {
    const nd = ndNew(text);
    ndOpen(nd.root).forEach(o => ndFill(nd, o));
    nd.sel = null;
    const seq = seqNew(text);
    seqOpen(seq.root).forEach(n => adopt(n, L.auto(n.L, n.R)));
    markStuck(seq.root);
    seq.sel = null;
    return { text, nd, seq, undo: [], redo: [] };
  }
  // 木の段の名前に、対応の組の番号と色を付ける
  function tagLabels(root, side) {
    root.querySelectorAll('.pt-label').forEach(lb => {
      const lx = lb.querySelector('.lb-x');
      const base = (lb.textContent.slice(0, lx ? lb.textContent.length - lx.textContent.length : undefined)).replace(/[0-9,\s]+$/, '').trim();
      const i = PAIR_OF[base];
      if (i == null) { lb.classList.add('c-none'); return; }
      lb.dataset.pair = i;
      lb.classList.add('pair', CONN_CLS[PAIRS[i][0]]);
      lb.title = PAIRS[i][1] + '（自然演繹）と ' + PAIRS[i][2] + '（シーケント計算）が対応する';
    });
    if (side === 'nd') {
      // 自然演繹の葉（仮定）は線が無いので、式そのものに印を付ける
      root.querySelectorAll('.pt-node:not(.has-label) > .pt-concl').forEach(c => {
        if (c.parentElement.querySelector(':scope > .pt-prems')) return;
        c.dataset.pair = PAIR_OF['仮定（葉）'];
        c.classList.add('pair-leaf');
      });
    }
  }
  function renderCmp(st) {
    const tree = $('#tree');
    const wrap = el('div', 'cmp');
    const col = (title, node, note) => {
      const c = el('div', 'cmp-col');
      c.appendChild(el('h3', null, title));
      c.appendChild(el('p', 'muted', note));
      const t = el('div', 'cmp-tree');
      t.appendChild(node);
      c.appendChild(t);
      return c;
    };
    const ndDone = !ndOpen(st.nd.root).length;
    const ndT = col('自然演繹', renderND(st.nd.root, st.nd),
      ndDone ? '上から下へ読む。仮定 [A] から始めて、規則で式を組み立てていく。' : '自然演繹では証明できない（示せない目標が残る）。');
    const seqT = col('シーケント計算', renderSeq(st.seq.root, st.seq),
      seqFails(st.seq.root).length ? '閉じられない葉（×）があるので、証明できない。' : '下から上へ読む。いちばん下の ⊢ 式を、規則で分解していく。葉はすべて公理 Ax。');
    tagLabels(ndT, 'nd');
    tagLabels(seqT, 'seq');
    wrap.appendChild(ndT);
    wrap.appendChild(seqT);
    tree.appendChild(wrap);
    // 対応の表
    const used = new Set([...tree.querySelectorAll('[data-pair]')].map(x => +x.dataset.pair));
    const tb = el('table', 'pairs');
    tb.appendChild(html('tr', null, '<th>自然演繹</th><th></th><th>シーケント計算</th><th class="muted">この木で使ったか</th>'));
    PAIRS.forEach(([c, a, b], i) => {
      const tr = html('tr', null, '<td><span class="pair ' + CONN_CLS[c] + '" data-pair="' + i + '">' + a + '</span></td><td>↔</td>'
        + '<td><span class="pair ' + CONN_CLS[c] + '" data-pair="' + i + '">' + b + '</span></td><td class="muted">' + (used.has(i) ? '使った' : '') + '</td>');
      tb.appendChild(tr);
    });
    tree.appendChild(el('h3', 'cmp-h', '規則の対応'));
    tree.appendChild(tb);
    tree.appendChild(el('p', 'muted', '段の名前（または表の名前）にマウスを乗せると、両方の木の、対応する段が光る。'
      + '自然演繹の「導入（I）」は、シーケント計算の「右（R）」に、「除去（E）」は「左（L）」に当たる。'
      + '自然演繹の RAA（背理法）には、1 つずつ対応する規則が無い。シーケント計算では ⊢ の右に式をいくつも置けることが、その役目をする。'));
  }
  function panelCmp(st) {
    const p = $('#panel');
    p.innerHTML = '';
    p.appendChild(el('h3', null, '見比べる'));
    // 2 つの体系の違いを、読む向きで見せる
    const d = el('div', 'cmp-dir');
    d.innerHTML = '<div><span class="arrow">↓</span><b>自然演繹</b><small>仮定から結論へ、上から下に読む</small></div>'
      + '<div><span class="arrow">↑</span><b>シーケント計算</b><small>結論を、下から上へ分解する</small></div>';
    p.appendChild(d);
    p.appendChild(el('p', 'muted', '段の名前に乗せると、もう一方の対応する段が光る'));
  }

  // ---- 真理値表 ----
  function renderTruth(st) {
    const sec = $('#truth');
    sec.hidden = !S.truth;
    if (!S.truth) return;
    sec.innerHTML = '';
    sec.appendChild(el('h3', null, '真理値表'));
    let q;
    try { q = L.parseSequent(st.text); } catch (e) { sec.appendChild(el('p', 'warn', e.message)); return; }
    if ([...q.L, ...q.R].some(L.isFOL)) {
      sec.appendChild(el('p', 'muted', '一階述語論理の式（∀ ∃ や P x）は、真理値表では調べられません。定義域（x が動く範囲）がいくらでも大きくなりうるからです。'
        + 'シーケント計算で閉じられない葉（×）が出たら、それが反例（有限のモデル）になります。'));
      return;
    }
    const t = L.truthTable(q.L, q.R);
    if (t.tooMany) { sec.appendChild(el('p', 'muted', '文字が ' + t.atoms.length + ' 種類あるので表にしない（6 種類まで）。')); return; }
    const main = new Set([...q.L, ...q.R].map(L.key));
    const tb = el('table', 'tt');
    const hr = el('tr');
    t.cols.forEach(c => { const th = html('th', main.has(L.key(c)) ? 'main' : '', fm(c)); hr.appendChild(th); });
    hr.appendChild(el('th', null, ''));
    tb.appendChild(hr);
    t.rows.forEach(r => {
      const tr = el('tr', r.counter ? 'cx' : '');
      r.vals.forEach((v, i) => tr.appendChild(el('td', (v ? 't' : 'f') + (main.has(L.key(t.cols[i])) ? ' main' : ''), v ? '真' : '偽')));
      tr.appendChild(el('td', 'note', r.counter ? '← 反例' : ''));
      tb.appendChild(tr);
    });
    sec.appendChild(tb);
    const n = t.rows.filter(r => r.counter).length;
    sec.appendChild(el('p', 'muted', n ? '反例が ' + n + ' 行。この式は証明できない' : '反例なし。どの行でも真（恒真）'));
    tb.title = (q.L.length ? '前提が全部真で、結論が偽になる行が反例' : '結論が偽になる行が反例') + '。太字の列が前提と結論';
  }

  // ---- 解説（両方の体系で共通の並べ方） ----
  function renderExplain(st) {
    const box = $('#explain');
    box.hidden = !S.explain;
    if (!S.explain) return;
    box.innerHTML = '';
    box.appendChild(el('h3', null, '解説（下の、示したいことから順に）'));
    const textOf = S.mode === 'nd' ? ndExplainText : seqExplainText;
    const walk = (n) => {
      const li = el('li');
      const line = html('div', 'ex-line', textOf(n));
      if (st.sel === n) line.classList.add('sel');
      line.onclick = () => { st.sel = n; st.hint = null; update(); };
      li.appendChild(line);
      const kids = n.kids;
      if (kids.length) {
        const ul = el('ul');
        kids.forEach(k => ul.appendChild(walk(k)));
        li.appendChild(ul);
      }
      return li;
    };
    const ul = el('ul', 'ex-tree');
    ul.appendChild(walk(st.root));
    box.appendChild(ul);
  }

  // =====================================================================
  // 規則の一覧
  // =====================================================================
  function buildGuide() {
    const g = $('#guide');
    const t = s => html('div', 'pt-concl', '<span class="m">' + texHTML(s) + '</span>');
    const vd = (top, bottom) => {
      const c = el('div', 'pt-concl');
      c.appendChild(html('div', 'vd m', '<div>' + texHTML(top) + '</div><div class="dots">⋮</div><div>' + texHTML(bottom) + '</div>'));
      return c;
    };
    const rule = (prems, concl, label, name) => {
      const w = el('div', 'rule');
      w.appendChild(box(prems.map(x => typeof x === 'string' ? t(x) : x), t(concl), label));
      if (name) w.appendChild(el('div', 'name', name));
      return w;
    };
    const rules = items => { const d = el('div', 'rules'); items.forEach(i => d.appendChild(i)); return d; };
    const h2 = s => g.appendChild(el('h2', null, s));
    const h3 = s => g.appendChild(el('h3', null, s));
    const para = s => g.appendChild(html('p', null, s));
    const m = s => '<span class="m">' + texHTML(s) + '</span>';
    // 規則の下に、その規則を日本語で読んだ一文を添える（2026-12-22 利用者「言葉足らず」「思いやりをもって」）
    const R = (prems, concl, label, reading) => {
      const w = rule(prems, concl, label);
      w.appendChild(html('div', 'reading', reading));
      return w;
    };

    // ---- 証明木とは ----
    h2('証明木って何？');
    para('「なぜその式が正しいと言えるのか」を、1 歩ずつ積み上げて見せる図です。'
      + '横線 1 本が 1 歩で、<b>線の上</b>がもう分かっていること、<b>線の下</b>がそこから言えることです。線の右の小さな字は、その 1 歩で使った規則の名前です。');
    const ex = el('div', 'guide-example');
    ex.appendChild(box([
      box([box([t('[p ∧ q]' + sup(1))], t('q'), '∧E'), box([t('[p ∧ q]' + sup(1))], t('p'), '∧E')], t('q ∧ p'), '∧I'),
    ], t('(p ∧ q) → (q ∧ p)'), '→I' + sup(1)));
    const exNote = el('ol', 'guide-steps');
    [
      'いちばん下が、示したい式「p かつ q ならば、q かつ p」です。',
      '「ならば」を示すには、前の半分 ' + m('p ∧ q') + ' を仮に正しいとして（<b>仮定</b>して）、後ろの半分 ' + m('q ∧ p') + ' を示せばよい（→I）。仮定には番号 1 を付けて ' + m('[p ∧ q]') + sup(1) + ' と書きます。',
      m('q ∧ p') + ' を示すには、' + m('q') + ' と ' + m('p') + ' をそれぞれ示せばよい（∧I）。',
      '仮定 ' + m('p ∧ q') + ' から、' + m('q') + ' も ' + m('p') + ' も取り出せる（∧E）。いちばん上がすべて仮定になったので、完成です。',
    ].forEach(x => exNote.appendChild(html('li', null, x)));
    const exWrap = el('div', 'guide-example-wrap');
    exWrap.appendChild(ex);
    exWrap.appendChild(exNote);
    g.appendChild(exWrap);
    para('図は上から下へ読みますが、作るときは<b>下から上へ</b>考えるのがふつうです（「これを示すには、何が言えればいい？」）。このアプリでも、下の目標を選んで規則を押すと、上に 1 段伸びます。');

    // ---- 記号 ----
    h2('記号の読み方');
    const sy = el('table', 'symbols');
    [
      ['p ∧ q', 'p かつ q', '両方とも正しい'],
      ['p ∨ q', 'p または q', '少なくとも片方は正しい'],
      ['p → q', 'p ならば q', 'p が正しいときは、q も正しい'],
      ['¬p', 'p でない', 'p は正しくない'],
      ['⊥', '矛盾', '決して成り立たないこと。¬p は「p ならば矛盾」と同じ'],
      ['∀ x, P x', 'すべての x について P x', ''],
      ['∃ x, P x', 'P x となる x がある', ''],
    ].forEach(([f, r, d]) => {
      const tr = el('tr');
      tr.appendChild(html('td', 'sym', m(f)));
      tr.appendChild(el('td', 'read', r));
      tr.appendChild(el('td', 'desc', d));
      sy.appendChild(tr);
    });
    g.appendChild(sy);
    para('このアプリは、読み違えないように、式の中に入った式には括弧を付けて見せます（' + m('¬(p ∨ q) → (¬p ∧ ¬q)') + ' のように）。'
      + '入力のときは括弧を省いてもかまいません。省いたときは、強い順に ¬、∧、∨、→ で結び付き、' + m('p → q → r') + ' は ' + m('p → (q → r)') + ' と読みます（Lean と同じ）。');

    // ---- 2 つの書き方 ----
    h2('自然演繹とシーケント計算');
    para('どちらも証明木の書き方で、示せる式は同じです。違うのは、1 歩の形です。');
    const two = el('div', 'guide-two');
    two.innerHTML = '<div><b>自然演繹</b><p>ふだん数学で書く証明に近い形。「仮定すると…。よって」と、分かっていることから言えることを積み上げる。</p></div>'
      + '<div><b>シーケント計算</b><p>示したいことを「' + m('左 ⊢ 右') + '」の形で持ち、式を 1 つずつばらしていく。手順が機械的なので、コンピュータで証明を自動で作るのに向いている。</p></div>';
    g.appendChild(two);

    // ---- 自然演繹の規則 ----
    h2('自然演繹の規則');
    para('規則の名前の <b>I</b> は「導入」（その記号を<b>作る</b>規則）、<b>E</b> は「除去」（その記号を<b>使う</b>規則）です。たとえば ∧I は「かつ」を作り、∧E は「かつ」を使います。');
    g.appendChild(rules([
      R(['A', 'B'], 'A ∧ B', '∧I', m('A') + ' と ' + m('B') + ' が言えたら、' + m('A ∧ B')),
      R(['A ∧ B'], 'A', '∧E', m('A ∧ B') + ' から、' + m('A') + ' だけ取り出せる（' + m('B') + ' も同じ）'),
      R(['A'], 'A ∨ B', '∨I', m('A') + ' が言えたら、「' + m('A') + ' または何か」も言える'),
      R(['A ∨ B', vd('[A]' + sup(1), 'C'), vd('[B]' + sup(2), 'C')], 'C', '∨E' + sup('1,2'), '場合分け。' + m('A') + ' の場合も ' + m('B') + ' の場合も ' + m('C') + ' になるなら、' + m('C')),
    ]));
    g.appendChild(rules([
      R([vd('[A]' + sup(1), 'B')], 'A → B', '→I' + sup(1), m('A') + ' を仮定して ' + m('B') + ' が示せたら、' + m('A → B')),
      R(['A → B', 'A'], 'B', '→E', m('A → B') + ' と ' + m('A') + ' から、' + m('B')),
      R([vd('[A]' + sup(1), '⊥')], '¬A', '¬I' + sup(1), m('A') + ' を仮定して矛盾が出たら、' + m('A') + ' ではない'),
      R(['¬A', 'A'], '⊥', '¬E', m('A') + ' と ' + m('¬A') + ' が両方言えたら、矛盾'),
    ]));
    g.appendChild(rules([
      R(['⊥'], 'C', '⊥E', '矛盾からは、何でも言える'),
      R([vd('[¬A]' + sup(1), '⊥')], 'A', 'RAA' + sup(1), '背理法。' + m('A') + ' でないと仮定して矛盾が出たら、' + m('A')),
    ]));
    h3('仮定と番号');
    para(m('[A]') + sup(1) + ' は「ここで ' + m('A') + ' を仮に正しいとした」という印です。仮定はどこでも使えるわけではなく、同じ番号の規則（たとえば →I' + sup(1) + '）の線より上でだけ使えます。'
      + 'その規則のところで仮定は役目を終えるので、「仮定を外す」と言います。⋮ は、その間の証明が入る場所です。');
    para('目標と同じ式が、使える仮定の中にあれば、その目標はそれで示せたことになります（「表示」の「自動で閉じる」は、これを自動でやります）。');

    // ---- シーケント計算 ----
    h2('シーケント計算の規則');
    para(m('Γ ⊢ Δ') + ' は「左の式が全部正しいなら、右の式のうち少なくとも 1 つは正しい」と読みます。' + m('Γ') + '、' + m('Δ') + ' は「そのほかの式（いくつでも、無くてもよい）」の意味です。');
    para('木は<b>下から上へ</b>読みます。いちばん下が示したいことで、規則を 1 回使うごとに、式が記号 1 つ分ばらされます。名前の <b>L</b> は ⊢ の左にある式を、<b>R</b> は右にある式をばらす規則です。');
    g.appendChild(rules([
      R([], 'Γ, A ⊢ A, Δ', 'Ax', '左と右に同じ式があれば、そこで閉じる（終わり）'),
      R([], 'Γ, ⊥ ⊢ Δ', '⊥L', '左に矛盾があれば、そこで閉じる'),
      R(['Γ, A, B ⊢ Δ'], 'Γ, A ∧ B ⊢ Δ', '∧L', '左の「かつ」は、2 つに分けて並べる'),
      R(['Γ ⊢ A, Δ', 'Γ ⊢ B, Δ'], 'Γ ⊢ A ∧ B, Δ', '∧R', '右の「かつ」は、両方を示すので 2 つに枝分かれ'),
    ]));
    g.appendChild(rules([
      R(['Γ, A ⊢ Δ', 'Γ, B ⊢ Δ'], 'Γ, A ∨ B ⊢ Δ', '∨L', '左の「または」は、場合分けで枝分かれ'),
      R(['Γ ⊢ A, B, Δ'], 'Γ ⊢ A ∨ B, Δ', '∨R', '右の「または」は、2 つに分けて並べる'),
      R(['Γ ⊢ A, Δ', 'Γ, B ⊢ Δ'], 'Γ, A → B ⊢ Δ', '→L', m('A') + ' を示す枝と、' + m('B') + ' を使う枝に分かれる'),
      R(['Γ, A ⊢ B, Δ'], 'Γ ⊢ A → B, Δ', '→R', m('A') + ' を左へ移して、' + m('B') + ' を示す'),
    ]));
    g.appendChild(rules([
      R(['Γ ⊢ A, Δ'], 'Γ, ¬A ⊢ Δ', '¬L', '¬ を外して、反対の側へ移す'),
      R(['Γ, A ⊢ Δ'], 'Γ ⊢ ¬A, Δ', '¬R', '¬ を外して、反対の側へ移す'),
    ]));
    para('上の端がすべて Ax か ⊥L で閉じれば完成です。どうやっても閉じない端（×）が残ったら、その式は証明できません。'
      + 'そのときは、その端の左にある文字を「正しい」、右にある文字を「正しくない」とすると、もとの式が成り立たない例（<b>反例</b>）になります。');

    // ---- ∀ ∃ ----
    h2('「すべて」と「ある」（∀ ∃）の規則');
    para(m('A(x)') + ' は x を含む式、' + m('A(t)') + ' は、その x を具体的なもの ' + m('t') + ' に置きかえた式です。');
    para(m('a') + ' は<b>新しい名前</b>です。まだどこにも出てきていない名前を使うのがポイントで、こうすると「都合のよいものを選んだわけではない」ことが保証されます。このアプリは新しい名前を自動で選びます。');
    g.appendChild(rules([
      R(['A(a)'], '∀ x, A(x)', '∀I', '何も決めていない新しい ' + m('a') + ' で言えたら、すべての x で言える'),
      R(['∀ x, A(x)'], 'A(t)', '∀E', 'すべての x で言えるなら、好きな ' + m('t') + ' で言える'),
      R(['A(t)'], '∃ x, A(x)', '∃I', m('t') + ' で言えたら、「言える x がある」'),
      R(['∃ x, A(x)', vd('[A(a)]' + sup(1), 'C')], 'C', '∃E' + sup(1), 'ある x を新しい名前 ' + m('a') + ' で呼んで、' + m('C') + ' を示す'),
    ]));
    g.appendChild(rules([
      R(['Γ ⊢ A(a), Δ'], 'Γ ⊢ ∀ x, A(x), Δ', '∀R', '新しい ' + m('a') + ' で示す'),
      R(['Γ, ∀ x, A(x), A(t) ⊢ Δ'], 'Γ, ∀ x, A(x) ⊢ Δ', '∀L', m('t') + ' の場合を左に足す（元の式も残す）'),
      R(['Γ, A(a) ⊢ Δ'], 'Γ, ∃ x, A(x) ⊢ Δ', '∃L', 'ある x を新しい ' + m('a') + ' と呼ぶ'),
      R(['Γ ⊢ ∃ x, A(x), A(t), Δ'], 'Γ ⊢ ∃ x, A(x), Δ', '∃R', m('t') + ' の場合を右に足す（元の式も残す）'),
    ]));
    para('∀L と ∃R は、別の ' + m('t') + ' でもう一度使えるように、元の式を残します。そのため ∀ ∃ のある式では、自動で探してもいつまでも終わらないことがあります。'
      + 'これはこのアプリの弱さではなく、どんな方法でも避けられないことが分かっています。このアプリは、ある回数で探すのをやめて「探しきれない（?）」と出します。');

    // ---- 古典と直観主義 ----
    h2('背理法を使わない立場（直観主義）');
    para('背理法（RAA）は、「' + m('A') + ' でないとすると矛盾する。だから ' + m('A') + '」という議論です。ふつうの数学（<b>古典論理</b>）では使ってよいことになっています。');
    para('一方、「' + m('A') + ' を示すなら、' + m('A') + ' そのものを組み立てて見せるべきだ」と考えて、背理法を使わない立場もあります。これを<b>直観主義論理</b>と言います。'
      + 'この立場では、' + m('¬¬p → p') + '（二重否定を外す）や ' + m('p ∨ ¬p') + '（どちらかは必ず正しい）が証明できなくなります。「表示」の「直観主義」を入れると、RAA が使えなくなります。');

    // ---- 自動 ----
    h2('答えを自動で作るしくみ');
    para('<b>シーケント計算</b>では、枝分かれしない規則から先に使って、式をばらしきります。このアプリの規則は「どの順に使っても、証明できる式なら必ず閉じる」ように作られているので、'
      + '手当たりしだいに試さなくても答えが見つかります。閉じない端が残れば、そこから反例が読めます。');
    para('<b>自然演繹</b>では、まず背理法を使わずに探し、見つからなければ、いちばん下で 1 回だけ背理法を使います（「' + m('A') + ' でない」と仮定して矛盾を出す）。'
      + '∀ ∃ のある式で、それでも見つからないときは、シーケント計算の答えを 1 歩ずつ自然演繹に書き直します（木は大きくなります）。');

    // ---- 言葉 ----
    h2('ほかの本で出てくる言葉');
    para('このページでは使わないようにしましたが、教科書などでよく出てくる名前です。');
    const dl = el('dl', 'glossary');
    [
      ['原子式', m('p') + ' や ' + m('P x') + ' のような、それ以上ばらせない一番小さい式'],
      ['項', '∀ ∃ の x に入れる「もの」の名前（このアプリでは a, b, c などの名前だけ）'],
      ['固有変数', 'このページで「新しい名前」と書いたもの'],
      ['公理', 'それだけで成り立つ、出発点の形。シーケント計算の Ax'],
      ['G3c', 'このアプリのシーケント計算の規則の名前。どの規則も「逆向きにも正しい」のが特徴'],
      ['LK', 'Gentzen が最初に作ったシーケント計算。G3c はこれを、自動で使いやすく直したもの'],
      ['G4ip', '背理法を使わない立場の、必ず終わるように工夫したシーケント計算。自然演繹の答え探しに使っている'],
      ['Glivenko の定理', '∀ ∃ の無い式では、「背理法ありで ' + m('A') + ' が言える」と「背理法なしで ' + m('¬¬A') + ' が言える」が同じ、という結果。いちばん下で 1 回だけ背理法を使えば足りる理由'],
      ['決定不能性（Church と Turing）', '∀ ∃ のある式では、証明できるかどうかを必ず答える方法が無い、という結果'],
    ].forEach(([k, v]) => { dl.appendChild(el('dt', null, k)); dl.appendChild(html('dd', null, v)); });
    g.appendChild(dl);
  }

  // =====================================================================
  // 全体
  // =====================================================================
  function start() {
    const inp = $('#formula');
    inp.value = L.expandAbbrev(inp.value, true);
    const text = inp.value.trim();
    try {
      S[S.mode] = S.mode === 'nd' ? ndNew(text) : S.mode === 'cmp' ? cmpNew(text) : seqNew(text);
      const q = L.parseSequent(text);
      const r = provable(q.L, q.R);
      let iok = null;
      if (S.mode === 'nd' && r.ok && !r.unknown) { try { iok = L.provableI(q.L, q.R[0]); } catch (e) { iok = null; } }
      // 式の性質は、木の上に小さな札で出す（長い文は書かない。2026-12-22）
      const fol = [...q.L, ...q.R].some(L.isFOL);
      setMsg(r.unknown ? '証明できるか、自動では決めきれない'
        : !r.ok ? '証明できない式。反例: ' + L.counterText(r.cm)
        : iok === true ? '直観主義でも証明できる'
        : iok === false ? '古典論理でだけ証明できる（RAA が要る）'
        : S.mode === 'nd' && fol ? '古典論理で証明できる'
        : '証明できる', true);
    } catch (e) {
      setMsg(e.message);
    }
    S.explain = false;
    $('#latex-out').hidden = true;
    update();
  }

  function update() {
    document.querySelectorAll('#tabs button').forEach(b => b.classList.toggle('on', b.dataset.mode === S.mode));
    $('#work').hidden = S.mode === 'guide';
    $('#guide').hidden = S.mode !== 'guide';
    if (S.mode === 'guide') return;
    $('#autoclose-wrap').hidden = S.mode !== 'nd';
    // 見比べるタブでは、組み立てのボタンを出さない
    ['#undo', '#redo', '#answer', '#clear', '#explain-wrap', '#export-btn'].forEach(x => $(x).hidden = S.mode === 'cmp');
    // 式がまだ無いとき・見比べるタブでは、組み立ての操作を出さない
    $('#undo').parentElement.hidden = $('#answer').parentElement.hidden = S.mode === 'cmp' || !S[S.mode];
    $('#export-btn').hidden = S.mode === 'cmp' || !S[S.mode];
    const st = S[S.mode];
    const tree = $('#tree');
    tree.innerHTML = '';
    const status = $('#status');
    status.className = '';
    status.title = '';
    $('#undo').disabled = !st || !st.undo.length;
    $('#redo').disabled = !st || !st.redo.length;
    ['#answer', '#clear', '#export-btn'].forEach(s => $(s).disabled = !st);
    $('#lean').hidden = S.mode !== 'nd';
    $('#intu-wrap').hidden = S.mode !== 'nd';
    $('#explain-chk').checked = !!S.explain;
    $('#truth-chk').checked = !!S.truth;
    $('#statusline').hidden = !st;
    $('#hyps').hidden = true;
    if (!st) {
      tree.appendChild(emptyState());
      $('#panel').innerHTML = '';
      $('#explain').hidden = true;
      $('#parts').hidden = true;
      $('#truth').hidden = true;
      renderNext();
      return;
    }
    if (S.mode === 'cmp') {
      renderCmp(st);
      panelCmp(st);
      status.textContent = '';
      $('#parts').hidden = true;
      $('#explain').hidden = true;
      renderTruth(st);
      renderNext();
      return;
    }
    if (S.mode === 'nd') {
      tree.appendChild(renderND(st.root, st));
      // 選んだ目標で使える仮定を、木の上に並べる（2026-12-22 利用者「使える仮定をメインウィンドウに」）
      const sel = st.sel && !st.sel.rule ? st.sel : null;
      const hy = $('#hyps');
      hy.hidden = !sel;
      if (sel) {
        hy.innerHTML = '<span class="hl-label">使える仮定</span>' + (sel.ctx.length ? '' : '<span class="none">なし</span>');
        // 押すと、その仮定をこの目標にどう使えるかが左に出る（仮定から考える入口）
        sel.ctx.forEach(h => {
          const on = st.use && st.use.node === sel && st.use.h === h;
          const b = btn(hypText(h), 'この仮定で、いまの目標に打てる手を見る', () => {
            st.use = on ? null : { node: sel, h }; st.pending = null; st.hint = null; update();
          }, 'hyp' + (on ? ' on' : ''));
          hy.appendChild(b);
        });
        if (sel.ctx.length) hy.appendChild(el('span', 'hl-note', '押すと、その仮定で打てる手が出ます'));
      }
      panelND(st);
      const open = ndOpen(st.root).length;
      if (open) status.textContent = '残りの目標 ' + open;
      else { status.textContent = '✓ 完成'; status.className = 'done'; record(st, 'proved'); }
    } else {
      tree.appendChild(renderSeq(st.root, st));
      panelSeq(st);
      const open = seqOpen(st.root).length, fails = seqFails(st.root);
      if (fails.length && fails.every(x => x.cut)) {
        status.textContent = '? 探しきれない葉がある';
        status.title = '一階述語論理では、証明できるかどうかを機械で決めきれないことがある';
      } else if (fails.length) {
        const ff = fails.find(x => !x.cut);
        status.textContent = '× 閉じられない葉がある';
        status.className = 'bad';
        setMsg('反例: ' + L.counterText(L.counterModel(ff)), true);
        record(st, 'counter');
      } else if (open) status.textContent = '残りのシーケント ' + open;
      else { status.textContent = '✓ 完成'; status.className = 'done'; record(st, 'proved'); }
    }
    renderParts(st);
    renderExplain(st);
    renderTruth(st);
    renderProblems();
    renderNext();
  }

  // ---- 次の問題（問題集の並びの次。自然演繹のタブでは「証明できない」問題を飛ばす） ----
  function probList() { return (window.PROBLEMS || []).flatMap(lv => lv.items.map(([text, kind]) => ({ text, kind, level: lv.level }))); }
  function nextProblem() {
    const list = probList(), st = S[S.mode];
    let i = -1;
    if (st) {
      const k = recKey('x', st.text);
      i = list.findIndex(p => recKey('x', p.text) === k);
    }
    for (let j = i + 1; j < list.length; j++) {
      if (S.mode === 'nd' && list[j].kind === 'x') continue;
      return list[j];
    }
    return null;
  }
  // 木ができあがったときの左の欄: 次にできることを 2 つだけ
  function doneCard() {
    const fails = S.mode === 'seq' && seqFails(S.seq.root).length;
    const d = el('div', 'donecard' + (fails ? ' bad' : ''));
    d.appendChild(el('p', 'dc-title', fails ? 'この式は証明できない' : '証明できました'));
    d.appendChild(el('p', 'dc-sub', fails ? '× の葉から反例が読める' : '段を押すと、そこから上をやり直せる'));
    const row = el('div', 'btns');
    const nx = el('button', 'primary', '次の問題');
    nx.onclick = goNext;
    nx.disabled = !nextProblem();
    const ex = el('button', null, S.explain ? '解説を閉じる' : '解説を読む');
    ex.onclick = () => { S.explain = !S.explain; update(); };
    row.appendChild(nx);
    row.appendChild(ex);
    d.appendChild(row);
    return d;
  }
  // 式がまだ無いときの、木の場所
  function emptyState() {
    const d = el('div', 'empty');
    d.innerHTML = '<p class="empty-title">証明したい式を入れて、はじめましょう</p>'
      + '<p class="empty-sub">例 <span class="m">' + L.show(L.parseFormula('p ∧ q → q ∧ p'), false, FM_H) + '</span></p>';
    const b = el('button', 'primary', '問題集から選ぶ');
    b.onclick = e => { e.stopPropagation(); togglePop($('#problems-btn'), $('#problems-pop')); };
    d.appendChild(b);
    return d;
  }
  // ---- 木の拡大・縮小と、つかんで動かす（2026-12-22 利用者「ズームインやアウト、掴んでドラッグ（地図みたいに）」） ----
  // 倍率は CSS の zoom で掛ける（transform と違って大きさが並びに効くので、はみ出た分はそのままスクロールで見られる）
  const ZOOMS = [0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 1, 1.15, 1.3, 1.5, 1.75, 2];
  function applyZoom() {
    const t = $('#tree');
    [...t.children].forEach(c => { c.style.zoom = S.zoom || 1; });
    $('#zoom-reset').textContent = Math.round((S.zoom || 1) * 100) + '%';
  }
  function setZoom(z, keepCenter) {
    const t = $('#tree'), old = S.zoom || 1;
    z = Math.min(2, Math.max(0.3, z));
    const cx = t.scrollLeft + t.clientWidth / 2;
    S.zoom = z;
    applyZoom();
    if (keepCenter) t.scrollLeft = cx * z / old - t.clientWidth / 2;
  }
  function stepZoom(dir) {
    const z = S.zoom || 1;
    const next = dir > 0 ? ZOOMS.find(x => x > z + 1e-6) : [...ZOOMS].reverse().find(x => x < z - 1e-6);
    if (next) setZoom(next, true);
  }
  function fitZoom() {
    const t = $('#tree');
    S.zoom = 1;
    applyZoom();
    const w = Math.max(...[...t.children].map(c => c.scrollWidth), 1);
    const avail = t.clientWidth - 24;
    setZoom(w > avail ? Math.max(0.3, avail / w) : 1, false);
    t.scrollLeft = 0;
  }
  function initTreePan() {
    const t = $('#tree'), view = $('#view');
    let start = null, moved = false;
    t.addEventListener('pointerdown', e => {
      if (e.button !== 0 || e.target.closest('button, input, textarea')) return;
      start = { x: e.clientX, y: e.clientY, sl: t.scrollLeft, st: view.scrollTop, id: e.pointerId };
      moved = false;
    });
    t.addEventListener('pointermove', e => {
      if (!start || e.pointerId !== start.id) return;
      const dx = e.clientX - start.x, dy = e.clientY - start.y;
      if (!moved && Math.hypot(dx, dy) < 5) return;   // 5px までは、ただのクリック
      if (!moved) { moved = true; t.setPointerCapture(e.pointerId); t.classList.add('panning'); }
      t.scrollLeft = start.sl - dx;
      view.scrollTop = start.st - dy;
    });
    const end = () => { if (start) { start = null; t.classList.remove('panning'); } };
    t.addEventListener('pointerup', end);
    t.addEventListener('pointercancel', end);
    // 動かした後のクリックで、段を選んでしまわないように
    t.addEventListener('click', e => { if (moved) { e.stopPropagation(); e.preventDefault(); moved = false; } }, true);
    t.addEventListener('wheel', e => {
      if (!e.ctrlKey) return;
      e.preventDefault();
      stepZoom(e.deltaY < 0 ? 1 : -1);
    }, { passive: false });
    $('#zoom-in').onclick = () => stepZoom(1);
    $('#zoom-out').onclick = () => stepZoom(-1);
    $('#zoom-reset').onclick = () => setZoom(1, true);
    $('#zoom-fit').onclick = fitZoom;
  }

  function renderNext() {
    applyZoom();
    const b = $('#next-prob');
    b.hidden = S.mode === 'guide';
    const p = nextProblem();
    b.disabled = !p;
    b.title = p ? '次の問題（' + p.level + '）: ' + p.text : 'これが問題集の最後の問題です';
    // いまの木が完成していたら（または反例が見つかったら）目立たせる
    const done = $('#status').classList.contains('done') || (S.mode === 'seq' && S.seq && seqFails(S.seq.root).some(x => !x.cut));
    b.classList.toggle('primary', !!done);
  }
  function goNext() {
    const p = nextProblem();
    if (!p) return;
    closePops();
    $('#formula').value = p.text;
    start();
  }

  // ---- 押したときだけ重ねて出す欄（問題集・記号の入れ方） ----
  // 左の欄にずっと置くと、目標と規則の欄が下へ押されてスクロールが要る（2026-12-20 利用者の指摘）
  function closePops() {
    document.querySelectorAll('.popover').forEach(p => { p.hidden = true; });
    document.querySelectorAll('.pop-btn').forEach(b => b.setAttribute('aria-expanded', 'false'));
  }
  function togglePop(btnEl, pop) {
    const open = pop.hidden;
    closePops();
    if (!open) return;
    const r = btnEl.getBoundingClientRect();
    pop.style.top = (r.bottom + 4) + 'px';
    pop.style.left = Math.max(8, r.left) + 'px';
    pop.style.maxHeight = (window.innerHeight - r.bottom - 16) + 'px';
    pop.hidden = false;
    // 右に寄ったボタンでは、欄の右端をボタンの右端にそろえる（画面の外にはみ出さない）
    if (r.left + pop.offsetWidth > window.innerWidth - 8) pop.style.left = Math.max(8, r.right - pop.offsetWidth) + 'px';
    btnEl.setAttribute('aria-expanded', 'true');
  }
  function initPops() {
    $('#problems-btn').onclick = e => { e.stopPropagation(); togglePop(e.currentTarget, $('#problems-pop')); };
    $('#help-btn').onclick = e => { e.stopPropagation(); togglePop(e.currentTarget, $('#help-pop')); };
    $('#view-btn').onclick = e => { e.stopPropagation(); togglePop(e.currentTarget, $('#view-pop')); };
    $('#export-btn').onclick = e => { e.stopPropagation(); togglePop(e.currentTarget, $('#export-pop')); };
    // 外を押す・Esc で閉じる
    document.addEventListener('click', e => { if (!e.target.closest('.popover')) closePops(); });
    document.addEventListener('keydown', e => { if (e.key === 'Escape') closePops(); });
    window.addEventListener('resize', closePops);
  }

  // ---- 左の欄の幅を、境目のドラッグで変える（幅はブラウザに覚えておく） ----
  const SIDE_KEY = 'proof_tree.sideWidth', SIDE_DEFAULT = 360, SIDE_MIN = 320;
  function setSide(w, save) {
    const max = Math.max(260, window.innerWidth * 0.7);
    // 左の欄は 320px より狭くしない（規則のボタンや入力欄が折り返して読みにくくなる。2026-12-22 利用者の指摘）
    w = Math.round(Math.min(max, Math.max(SIDE_MIN, w)));
    $('#side').style.width = w + 'px';
    if (save) { try { localStorage.setItem(SIDE_KEY, String(w)); } catch (e) { /* 置けなくても動く */ } }
  }
  function initSplitter() {
    const sp = $('#splitter'), side = $('#side');
    let saved = null;
    try { saved = Number(localStorage.getItem(SIDE_KEY)); } catch (e) { /* なし */ }
    if (saved) setSide(saved, false);
    sp.addEventListener('pointerdown', e => {
      e.preventDefault();
      sp.setPointerCapture(e.pointerId);
      const x0 = e.clientX, w0 = side.getBoundingClientRect().width;
      sp.classList.add('drag');
      document.body.classList.add('resizing');
      const move = ev => setSide(w0 + ev.clientX - x0, false);
      const up = () => {
        sp.removeEventListener('pointermove', move);
        sp.removeEventListener('pointerup', up);
        sp.classList.remove('drag');
        document.body.classList.remove('resizing');
        setSide(side.getBoundingClientRect().width, true);
      };
      sp.addEventListener('pointermove', move);
      sp.addEventListener('pointerup', up);
    });
    sp.addEventListener('dblclick', () => setSide(SIDE_DEFAULT, true));
    sp.addEventListener('keydown', e => {
      const d = e.key === 'ArrowLeft' ? -20 : e.key === 'ArrowRight' ? 20 : 0;
      if (d) { e.preventDefault(); setSide(side.getBoundingClientRect().width + d, true); }
    });
  }

  function init() {
    renderProblems();
    initSplitter();
    initPops();
    $('#next-prob').onclick = goNext;
    initTreePan();
    abbrevInput($('#formula'));
    $('#start').onclick = start;
    $('#formula').onkeydown = e => { if (e.key === 'Enter') start(); };
    document.querySelectorAll('#tabs button').forEach(b => b.onclick = () => {
      S.mode = b.dataset.mode;
      setMsg('');
      S.explain = false;
      $('#latex-out').hidden = true;
      if (S.mode !== 'guide') {
        const st = S[S.mode];
        if (!st && $('#formula').value.trim()) { start(); return; }
        if (st) $('#formula').value = st.text;
      }
      update();
    });
    $('#fullparen').onchange = () => update();
    $('#intu').onchange = () => { if (S.nd) S.nd.hint = null; setMsg(''); update(); };
    // 見比べる: 対応する段を光らせる
    document.addEventListener('mouseover', e => {
      const t = e.target.closest && e.target.closest('[data-pair]');
      document.querySelectorAll('.pair-on').forEach(x => x.classList.remove('pair-on'));
      if (!t || S.mode !== 'cmp') return;
      document.querySelectorAll('[data-pair="' + t.dataset.pair + '"]').forEach(x => x.classList.add('pair-on'));
    });
    // 式の構造: マウスの下の、いちばん内側の部分式だけを濃く残し、同じ式のほかの部分を薄くする。
    // 光らせるのは証明木と部品置き場の式だけ（問題集・ボタン・説明の式では何もしない。2026-12-22 利用者の指摘）
    let hl = null;
    document.addEventListener('mouseover', e => {
      let t = e.target.closest && e.target.closest('.sf');
      if (t && !t.closest('#tree, #parts')) t = null;
      if (t === hl) return;
      if (hl) { hl.classList.remove('hl'); const m = hl.closest('.m'); if (m) m.classList.remove('hov'); }
      hl = t;
      if (hl) { hl.classList.add('hl'); const m = hl.closest('.m'); if (m) m.classList.add('hov'); }
    });
    $('#undo').onclick = undo;
    $('#redo').onclick = redo;
    document.addEventListener('keydown', e => {
      if (e.target.tagName === 'INPUT' || e.target.tagName === 'TEXTAREA') return;
      if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === 'z' && !e.shiftKey) { e.preventDefault(); undo(); }
      else if ((e.ctrlKey || e.metaKey) && (e.key.toLowerCase() === 'y' || (e.key.toLowerCase() === 'z' && e.shiftKey))) { e.preventDefault(); redo(); }
    });
    $('#answer').onclick = () => {
      const st = S[S.mode];
      if (!st) return;
      if (S.mode === 'nd') ndAnswer(st, ndOpen(st.root)); else seqAuto(st, seqOpen(st.root));
    };
    $('#clear').onclick = () => {
      const st = S[S.mode];
      if (!st) return;
      act(st, () => {
        if (S.mode === 'nd') { ndReset(st.root); st.next = 1; autoClose(st, st.root); } else seqReset(st.root);
      });
      st.sel = S.mode === 'nd' ? ndOpen(st.root)[0] || null : st.root;
      S.explain = false;
      setMsg('');
      update();
    };
    $('#explain-chk').onchange = e => { S.explain = e.target.checked; update(); };
    $('#truth-chk').onchange = e => { S.truth = e.target.checked; update(); };
    $('#autoclose').onchange = () => {
      const st = S.nd;
      if (st && $('#autoclose').checked) { act(st, () => autoClose(st, st.root)); update(); }
    };
    $('#lean').onclick = () => {
      const st = S.nd;
      if (!st || S.mode !== 'nd') return;
      closePops();
      const code = L.toLean(st.root, st.root.ctx);
      const out = $('#latex-out');
      out.value = '-- Lean 4（mathlib なし）でそのまま通る形。まだ示していない目標は sorry。\n'
        + '-- 手元で確かめるには、ファイルに保存して: lean ファイル名.lean\n\n' + code;
      out.hidden = false;
      out.select();
      if (navigator.clipboard) navigator.clipboard.writeText(out.value).then(
        () => setMsg('Lean 4 の証明をクリップボードに写しました。', true), () => {});
    };
    $('#latex').onclick = () => {
      const st = S[S.mode];
      if (!st) return;
      closePops();
      const body = S.mode === 'nd' ? ndTex(st.root) : seqTex(st.root);
      const out = $('#latex-out');
      out.value = '% \\usepackage{bussproofs}\n\\begin{prooftree}\n' + body + '\n\\end{prooftree}\n';
      out.hidden = false;
      out.select();
      if (navigator.clipboard) navigator.clipboard.writeText(out.value).then(
        () => setMsg('LaTeX をクリップボードに写しました。', true), () => {});
    };
    buildGuide();
    update();
  }
  init();
})();
