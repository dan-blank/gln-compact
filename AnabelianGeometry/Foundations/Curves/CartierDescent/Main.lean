import Mathlib
import AnabelianGeometry.Foundations.Curves.CartierDescent.Part02
import AnabelianGeometry.Foundations.Curves.FieldOfDefinition.Main
import AnabelianGeometry.Foundations.Curves.RationalDivisors.Subgroup
import AnabelianGeometry.Foundations.Curves.RationalDivisors.Difference
import AnabelianGeometry.Foundations.Curves.UltraproductGenus.DivisorSums

noncomputable section

open Classical

namespace PadicSections.G.LogDerivInverseDivisor

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.FrobeniusSpanRoots

theorem gl_neg (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (E : IntermediateField K Ω) (Y : C.Dv)
    (hY : Y ∈ RationallySpannedDivisors C E) : -Y ∈ RationallySpannedDivisors C E := by
  obtain ⟨G, hG, -⟩ := placeDivisorFifthStatement_of rationalDivisorDifference_holds p K k Ω hp hU C hC E
  exact (hG (-Y)).1 (G.neg_mem ((hG Y).2 hY))

end PadicSections.G.LogDerivInverseDivisor
