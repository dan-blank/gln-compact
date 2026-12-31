import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.AlgebraicIndependence

noncomputable section

namespace PadicSections
namespace G
namespace AddLValEmbB

open Polynomial Cardinal

variable {k0 K : Type} [Field k0] [Field K] [Algebra k0 K]

theorem algOver (hF : B.IsFunField k0 K) (u : K) (hu : Transcendental k0 u) :
    Algebra.IsAlgebraic (IntermediateField.adjoin k0 {u}) K := by
  obtain ⟨-, ⟨x, -, halg⟩, -⟩ := hF
  have : Algebra.IsAlgebraic (Algebra.adjoin k0 {x}) K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp halg
  have hle : Algebra.trdeg k0 K ≤ #(Unit) := by
    have := Algebra.IsAlgebraic.trdeg_le_cardinalMk k0 ({x} : Set K)
    simpa using this
  have hind : AlgebraicIndependent k0 (fun _ : Unit => u) :=
    algebraicIndependent_unique_type_iff.mpr hu
  have hb := hind.isTranscendenceBasis_of_trdeg_le_of_finite hle
  have := hb.isAlgebraic
  rw [Set.range_const] at this
  exact IntermediateField.isAlgebraic_adjoin_iff_top.mpr this

end AddLValEmbB
end G
end PadicSections
