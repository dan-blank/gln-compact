import Mathlib
import AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.Defs
import AnabelianGeometry.Foundations.Assembly.KummerReduction.Algebraicity
import AnabelianGeometry.Foundations.Valuations.NewtonBounds.Defs
import AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.RepeatedWords

noncomputable section

namespace PadicSections
namespace G
namespace WordRepresentedFamily

open TruncatedWittModel KummerReductionSourceData WordOperatorAppend

section Gen

variable {W : Type} [CommRing W] {p : W} {Sg : Type}

def Rep (M : Model W p Sg) (κ : ℕ) (B : M.L κ →ₗ[PowerQuotientRing W p κ] M.L κ) (u : List Sg) : Prop :=
  ∀ x : M.L κ, (B x : M.A κ) = M.ModelWordOperator κ u x

theorem rep_mul (M : Model W p Sg) (κ : ℕ) {B B' : M.L κ →ₗ[PowerQuotientRing W p κ] M.L κ} {u u' : List Sg}
    (h : Rep M κ B u) (h' : Rep M κ B' u') : Rep M κ (B * B') (u' ++ u) := by
  intro x
  rw [Module.End.mul_apply, h, h', tw_append, Module.End.mul_apply]

end Gen

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}

end WordRepresentedFamily
end G
end PadicSections
