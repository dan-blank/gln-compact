module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.PolynomialClass
public import AbcConjecture.Foundations.WittJets.WittPolynomials.PowerLocus.MonomialFactors

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials.PowerLocus
open MvPolynomial WittJetsTheory

section near
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittJetsTheory.Fil S} {m : ℕ} {a a' b b' : WittVector p S}

structure Near (Φ : WittJetsTheory.Fil S) (m : ℕ) (a b : WittVector p S) : Prop where
  base : ComponentsInFiltration Φ 0 m b
  diff : ComponentsInFiltration Φ (-1) m (a - b)

theorem Near.left (hm : Monotone Φ.F) (h : Near Φ m a b) : ComponentsInFiltration Φ 0 m a := by
  simpa using (h.diff.mono hm (by norm_num : (-1 : ℤ) ≤ 0)).add h.base

theorem Near.sub (h : Near Φ m a b) (h' : Near Φ m a' b') : Near Φ m (a - a') (b - b') := by
  refine ⟨by simpa [sub_eq_add_neg] using h.base.add h'.base.neg, ?_⟩
  have : a - a' - (b - b') = a - b + -(a' - b') := by ring
  rw [this]
  exact h.diff.add h'.diff.neg

theorem Near.mul (hm : Monotone Φ.F) (h : Near Φ m a b) (h' : Near Φ m a' b') : Near Φ m (a * a') (b * b') := by
  refine ⟨(h.base.mul h'.base).of_eq (by simp), ?_⟩
  have : a * a' - b * b' = (a - b) * a' + b * (a' - b') := by ring
  rw [this]
  exact ((h.diff.mul (h'.left hm)).of_eq (by simp)).add ((h.base.mul h'.diff).of_eq (by simp))

theorem Near.pow (hm : Monotone Φ.F) (h : Near Φ m a b) (e : ℕ) : Near Φ m (a ^ e) (b ^ e) := by
  induction e with
  | zero => exact ⟨by simpa using ComponentsInFiltration.one, by simpa using ComponentsInFiltration.zero⟩
  | succ e ih => rw [pow_succ, pow_succ]; exact ih.mul hm h
end near

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)

end AbcFoundations.WittJets.WittPolynomials.PowerLocus
