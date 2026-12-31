import GaussianModel.SteinbergRankThree.Picard.TaylorMonoidPolynomialDerivatives
import GaussianModel.SteinbergRankThree.Picard.Slices.Cover.Main
import GaussianModel.SteinbergRankThree.Picard.Minors.Defs
import GaussianModel.SteinbergRankThree.Picard.Nets.CoxRing

namespace SteinbergRankThree.Picard
open Maass Finset Filter Topology MeasureTheory

namespace Cox
variable {Λ S : Type} [AddCommMonoid Λ] [CommRing S] {C : Cox Λ S} {P : Λ → ℝ} {a b : Λ}

variable (C) in
def cone : AddSubmonoid Λ := .closure {μ | ∃ (n : ℕ) (x : Fin n → S), C.IsNet μ x}

theorem exists_sum (h : a ∈ C.cone) : ∃ (m : ℕ) (l : Fin m → Λ), (∀ j, ∃ (n : ℕ) (x : Fin n → S), C.IsNet (l j) x) ∧ ∑ j, l j = a :=
  have ⟨l, m, e⟩ := AddSubmonoid.exists_list_of_mem_closure h
  ⟨_, l.get, fun _ => m _ (by simp), by simpa⟩

theorem exists_ray (h : P ∈ Submodule.span ℝ {P | C.IsHilbert P}) (p : a ∈ C.cone) (q : b ∈ C.cone) :
    ∃ f : Polynomial ℝ, ∀ k : ℕ, P (a + k • b) = f.eval (k : ℝ) := by
  induction h using Submodule.span_induction with
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ h k => obtain ⟨f, h⟩ := h; obtain ⟨g, k⟩ := k; exact ⟨f + g, by simp [h, k]⟩
  | smul c _ _ h => obtain ⟨f, h⟩ := h; exact ⟨c • f, by simp [h]⟩
  | mem P h =>
    obtain ⟨_, l, p', rfl⟩ := exists_sum p
    obtain ⟨_, l', q', rfl⟩ := exists_sum q
    choose n x nets using show ∀ j, ∃ (n : ℕ) (x : Fin n → S), C.IsNet (Sum.elim l l' j) x from Sum.forall.2 ⟨p', q'⟩
    obtain ⟨f, e, -⟩ := IsHilbert.exists_slices h nets
    refine ⟨MvPolynomial.aeval (Sum.elim 1 fun _ => .X) f, fun k => ?_⟩
    rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
    convert e (Sum.elim 1 fun _ => k) using 1
    · simp [smul_sum]
    · exact congr(MvPolynomial.eval $(by ext (_ | _) <;> simp) f)

theorem IsHilbert.of_eqOn {Q} (h : C.IsHilbert P) (e : ∀ a ∈ C.cone, Q a = P a) : C.IsHilbert Q := fun κ _ _ l _ _ nets => by
  simpa only [fun a : κ → ℕ => e (∑ j, a j • l j) (sum_mem fun j _ => nsmul_mem (show l j ∈ C.cone from AddSubmonoid.subset_closure ⟨_, _, nets j⟩) _)]
    using h nets

variable (C) in
def DegLt (n : ℕ) (P : Λ → ℝ) : Prop := ∀ a ∈ C.cone, ∀ b ∈ C.cone, ∑ k ∈ range (n + 1), ((-1 : ℤ) ^ (k + n) * n.choose k) • P (a + k • b) = 0

theorem IsHilbert.degLt (h : C.IsHilbert P) {d : ℕ} (growth : ∀ a b, ∃ C, ∀ᶠ n : ℕ in atTop, |P (a + n • b)| ≤ C * n ^ d) : C.DegLt (d + 1) P :=
  fun a p b q => by
    obtain ⟨f, e⟩ := exists_ray (Submodule.subset_span (Set.mem_ofPred.2 h)) p q
    obtain ⟨C, l⟩ := growth a b
    simp only [e] at l ⊢
    refine Eq.trans ?_ (congrFun (f.fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_of_le (natDegree_le_of_growth l))) 0)
    rw [fwdDiff_iter_eq_sum_shift]
    exact sum_congr rfl fun n m => by rw [neg_one_pow_congr (n := d + 1 - n) (by grind)]; simp

end Cox

open Minors

variable [Datum] {σ : Scale} {r : ℕ}

end SteinbergRankThree.Picard
