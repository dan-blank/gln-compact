import AbelianVarieties.PadicPeriodBound.JetGap.IntervalCuts

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundJetGap
open AbcFoundations HCone HeightLimitLattices PeriodBoundGradedLattices
open HeightLimitLattices.Gr FiniteLengthSystem PP Classical PeriodBoundGradedLattices.Gr
namespace Gq
variable {A : Arith} {dg : Degree A} {C : ℝ} {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
theorem tauAt_nonneg (q) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : 0 ≤ A.tauAt q t S := ENNReal.toReal_nonneg
theorem cutTorsion_nonneg_and_sum_le_height (q) (E : ℕ → ι → Prop) : ∀ k (S : A.M.Sub ι), 0 ≤ tc q E k S
  | 0, _ => le_rfl
  | k + 1, _ => add_nonneg (tauAt_nonneg _ _ _) (cutTorsion_nonneg_and_sum_le_height q E k _)
theorem height_cutTorsion_bound (T : TauLaws dg) (H : HtLaws dg C) {Q : Form ι} (hQ : Q.PosDef) {E : ℕ → ι → Prop} (h : ∀ i x, Q (pv (E i) x) ≤ Q x)
    (P : Finset Nat.Primes) : ∀ k (S : A.M.Sub ι), A.Word S →
    HeightForForm dg (cuts E k S) Q + ∑ q ∈ P, Real.log q.1 * tc q E k S ≤ HeightForForm dg S Q + k * (2 * (C * mu (2 * card ι)))
  | 0, _, _ => by simp [cuts, tc]
  | k + 1, S, hS => by
    have i := height_cutTorsion_bound T H hQ h P k _ (cut_word (E := E k) hS)
    have g := H.gate (prj (E k)) S Q Q 0 hS hQ hQ fun x => by simpa [re_prj] using h k x
    have s := H.sup_inf _ _ Q (word_kerQ4 (prj (E k)) hS) (Word.map (prj (E k)) hS) hQ
    rw [cut_inf, H.bot _ hQ] at s
    have t : ∑ q ∈ P, Real.log q.1 * A.tauAt q (pz (E k)) S ≤ tauQ (prj (E k)) S :=
      ((Arith.summable_tau (dg.summable _ _ hS)).sum_le_tsum P fun q _ =>
        mul_nonneg (Real.log_natCast_nonneg _) (tauAt_nonneg _ _ _)).trans (T.int _ S hS).1.ge
    have c := mul_le_mul_of_nonneg_left (mu_mono (show card ι ≤ 2 * card ι by omega)) (zero_le_one.trans H.one_le)
    rw [← two_mul] at g
    simp only [cuts, tc, mul_add, Finset.sum_add_distrib]
    change HeightForForm dg (cut (E k) S) Q + _ ≤ _ at s
    push_cast
    linarith

variable (ε : ι × ν ≃ κ)
variable {ε}
end Gq
end PeriodBoundJetGap
