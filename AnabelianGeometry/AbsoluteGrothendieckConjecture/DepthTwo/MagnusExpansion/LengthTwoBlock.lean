import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DegreeThreeEquations
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeDerivation

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo
  Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section Blk

variable {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V] {g : ℕ}
  {gen : Fin g × Fin 2 → V} {ρ : H0 →* MulAut V} {μ : V → List (Fin (g * 2)) → ℤ_[p]}
  {A : padicInertiaSubgroup p → Matrix (nonemptyWordLe (g * 2) 2) (nonemptyWordLe (g * 2) 2) ℤ_[p]}
  {A3 : padicInertiaSubgroup p → Matrix (nonemptyWordLe (g * 2) 3) (nonemptyWordLe (g * 2) 3) ℤ_[p]}

theorem action_lengthThree_eq_on_letter (hμ : isMagnusSeries p gen μ) (hA : isMagnusCoordAction p ρ μ 2 A)
    (hA3 : isMagnusCoordAction p ρ μ 3 A3) (σ : H0) (w : nonemptyWordLe (g * 2) 2) (b : Fin (g * 2)) :
    A3 σ (wordLengthTwoToThree w) (letterWordLeThree b) = A σ w (wordOfLetter b) := by
  have h3 := hA3.1 σ (surfaceBasisTop gen b : V) (wordLengthTwoToThree w)
  have h2 := hA.1 σ (surfaceBasisTop gen b : V) w
  rw [hμ.2.2.2 b, sum_nonemptyWordLe_three] at h3
  rw [hμ.2.2.2 b, sum_nonemptyWordLe_two] at h2
  simp [wordSeriesOnePlusX, letterWordLeThree, pairWordLeThree, wordThreeLengthThree, wordOfLetter_val, wordOfPair_val] at h3 h2
  exact h3.symm.trans h2

theorem action_lengthThree_eq_on_pair (hμ : isMagnusSeries p gen μ) (hA : isMagnusCoordAction p ρ μ 2 A)
    (hA3 : isMagnusCoordAction p ρ μ 3 A3) (σ : H0) (w : nonemptyWordLe (g * 2) 2) (j k : Fin (g * 2)) :
    A3 σ (wordLengthTwoToThree w) (pairWordLeThree j k) = A σ w (wordOfPair j k) := by
  have z3 : ∀ a b c, A3 σ (wordLengthTwoToThree w) (wordThreeLengthThree a b c) = 0 := fun a b c =>
    hA3.2.1 σ _ _ (by show w.1.length < 3; have := w.2.2; omega)
  have h1 := fun b => action_lengthThree_eq_on_letter hμ hA hA3 σ w b
  have h3 := hA3.1 σ ((surfaceBasisTop gen j : V) * (surfaceBasisTop gen k : V)) (wordLengthTwoToThree w)
  have h2 := hA.1 σ ((surfaceBasisTop gen j : V) * (surfaceBasisTop gen k : V)) w
  rw [hμ.2.2.1, hμ.2.2.2 j, hμ.2.2.2 k, sum_nonemptyWordLe_three] at h3
  rw [hμ.2.2.1, hμ.2.2.2 j, hμ.2.2.2 k, sum_nonemptyWordLe_two] at h2
  simp only [z3, zero_mul, Finset.sum_const_zero, add_zero, h1] at h3
  simp [wordSeriesMul, Finset.sum_range_succ, wordSeriesOnePlusX, letterWordLeThree, pairWordLeThree,
    wordOfLetter_val, wordOfPair_val] at h3 h2
  exact add_left_cancel (h3.symm.trans h2)

end Blk

theorem wordLengthTwoToThree_inj {h : ℕ} (a b : nonemptyWordLe h 2) : wordLengthTwoToThree a = wordLengthTwoToThree b ↔ a = b := by
  simp [wordLengthTwoToThree, Subtype.ext_iff]

theorem vnorm_restrict_lengthTwo_le {h : ℕ} (x : nonemptyWordLe h 3 → ℂ_[p]) :
    vectorSupNorm p (fun w => x (wordLengthTwoToThree w)) ≤ vectorSupNorm p x := by
  rw [vnorm_eq, vnorm_eq]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun w => norm_le_pi_norm x (wordLengthTwoToThree w)

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
