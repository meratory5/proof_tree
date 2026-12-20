// node tests/test_lean.js — 自然演繹の自動証明を Lean 4 に書き出し、手元の Lean で本当に通るかを確かめる。
// Lean は ~/.elan/toolchains/leanprover--lean4---v4.26.0（無ければ、ある中でいちばん新しいもの）。
// 書き出したファイルは tests/out_lean/（git には入れない）。
'use strict';
const fs = require('fs');
const path = require('path');
const os = require('os');
const { execFileSync } = require('child_process');
const L = require('../js/logic.js');

const tc = path.join(os.homedir(), '.elan', 'toolchains');
const vers = fs.existsSync(tc) ? fs.readdirSync(tc).filter(d => d.startsWith('leanprover--lean4---')).sort() : [];
if (!vers.length) { console.log('Lean が見つからないので飛ばす'); process.exit(0); }
const ver = vers.includes('leanprover--lean4---v4.26.0') ? 'leanprover--lean4---v4.26.0' : vers[vers.length - 1];
const lean = path.join(tc, ver, 'bin', process.platform === 'win32' ? 'lean.exe' : 'lean');

const cases = [
  'p → p', 'p ∧ q → q ∧ p', 'p ∨ q → q ∨ p', 'p → q, p ⊢ q', '(p → q) → (q → r) → p → r',
  'p ∧ (q ∨ r) → p ∧ q ∨ p ∧ r', '(p → q) → ¬q → ¬p', 'p → ¬¬p', '¬(p ∨ q) → ¬p ∧ ¬q', 'False → p',
  '¬¬p → p', 'p ∨ ¬p', '((p → q) → p) → p', '¬(p ∧ q) → ¬p ∨ ¬q', '(p → q) ∨ (q → p)',
  '((p ∧ q) → r) → p → q → r', '((p ∨ q) → r) → (p → r) ∧ (q → r)', '(p ↔ q) → (q ↔ p)', '¬¬¬p → ¬p',
  '(p ∨ q) ∧ ¬p → q', 'h1 → h1', 'p ∧ q ⊢ q', 'p ∨ q, ¬p ⊢ q',
  // 一階述語論理
  '∀ x, P x ⊢ P a', '(∀ x, P x → Q x) → (∀ x, P x) → ∀ x, Q x', '(∃ x, ∀ y, R x y) → ∀ y, ∃ x, R x y',
  '¬(∀ x, P x) → ∃ x, ¬P x', '(∀ x, P x) → ∃ x, P x', '∃ x, P x → ∀ y, P y',
  '(∃ x, P x ∧ Q x) → (∃ x, P x) ∧ ∃ x, Q x', '(∀ x, P x) ∧ (∀ x, Q x) → ∀ x, P x ∧ Q x',
  '¬(∃ x, P x) → ∀ x, ¬P x', '(∀ x, ¬¬P x) → ¬¬∀ x, P x', '∀ x, P x → Q x, P a ⊢ Q a', '(∀ x, p) → p',
];
const out = path.join(__dirname, 'out_lean');
fs.mkdirSync(out, { recursive: true });
let src = '-- tests/test_lean.js が書き出した。Lean ' + ver + '\n\n';
cases.forEach((s, i) => {
  const q = L.parseSequent(s);
  const r = L.ndProve(q.L, q.R[0]);
  const { tree, premHyps } = L.derToTree(r);
  src += '-- ' + s + '\n' + L.toLean(tree, premHyps, 'ex' + (i + 1)) + '\n';
});
const file = path.join(out, 'All.lean');
fs.writeFileSync(file, src, 'utf8');
try {
  const res = execFileSync(lean, [file], { encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] });
  if (res.trim()) { console.log(res); }
  console.log(cases.length + ' 式すべて Lean（' + ver + '）で通った');
} catch (e) {
  console.log('NG: Lean がエラーを出した\n' + (e.stdout || '') + (e.stderr || ''));
  process.exit(1);
}
