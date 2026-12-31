import AbelianVarieties.EllipticCurves.ExtensionFieldPoints

namespace Map
open WeierstrassCurve Polynomial
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F] {W : WeierstrassCurve K}

lemma veluGy_eq_zero_iff {Q : W.toAffine.Point} (h : Q ≠ 0) : veluGy Q = 0 ↔ 2 • Q = 0 := by
  rw [two_nsmul, add_eq_zero_iff_neg_eq, veluGy]
  refine ⟨fun e => pt_ext (neg_ne_zero.2 h) h (xCoord_neg₆ _) ?_, fun e => ?_⟩
  · linear_combination yCoord_neg h + e
  · linear_combination (congrArg yc e) - yCoord_neg h

lemma twoTorsionPolynomial_ne_zero [W.IsElliptic] : W.twoTorsionPolynomial.toPoly ≠ 0 := fun e => by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := Cubic.mk.inj ((Cubic.toPoly_eq_zero_iff _).1 e)
  refine W.isUnit_Δ.ne_zero ?_
  rw [Δ, h₂, h₄]
  linear_combination -2 * W.b₄ ^ 3 * h₁

variable [W.IsElliptic] {G : AddSubgroup W.toAffine.Point} {S : Finset W.toAffine.Point}
  (hS : ∀ Q ∈ S, Q ∈ G ∧ Q ≠ 0 ∧ (-Q ∈ S → -Q = Q)) (hG : ∀ Q ∈ G, Q ≠ 0 → Q ∈ S ∨ -Q ∈ S)
  {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) [v.IsTrivialOn K]
include hS hG

end Map
