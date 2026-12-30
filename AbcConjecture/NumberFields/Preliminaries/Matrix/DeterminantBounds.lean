module
public import Mathlib

@[expose] public section

namespace AbcNumberFields.Preliminaries₃

private def quadPoint {g : ℕ} : Option {p : Fin g × Fin g // p.1 ≤ p.2} → Fin g → ℤ
  | none, _ => 0
  | some q, k => if k = q.1.1 ∨ k = q.1.2 then 1 else 0

@[simp] private lemma quadPoint_none {g : ℕ} (k : Fin g) : quadPoint none k = 0 := rfl

@[simp] private lemma quadPoint_some {g : ℕ} (q : {p : Fin g × Fin g // p.1 ≤ p.2}) (k : Fin g) :
    quadPoint (some q) k = if k = q.1.1 ∨ k = q.1.2 then 1 else 0 := rfl

end AbcNumberFields.Preliminaries₃
