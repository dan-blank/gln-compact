import Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
import Reciprocity.RegularWeight.Families.UnitTorsion.Main
import Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.FirstBlockPeriods
import Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.DeRhamEigenbasis
import Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.InvariantTransfer
import Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.TorsionFreeQuotient
import Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.KernelsAndMinors
import Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.ClosedAndOpen
import Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Derivations
section

open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
namespace IntegralPointValues
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def pointToIntegers {E : PadicCoeffField p} (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (y : PolarisedDeformation.Pt A) (E' : PadicCoeffField p) (hy : ∀ a, y a ∈ E') : A.R →+* PadicHodge.OE E' where
  toFun a := ⟨y a, hy a, LocalLiftingRing.pt_le A y a⟩
  map_one' := Subtype.ext (map_one y)
  map_mul' a b := Subtype.ext (map_mul y a b)
  map_zero' := Subtype.ext (map_zero y)
  map_add' a b := Subtype.ext (map_add y a b)

theorem pointToIntegers_val {E : PadicCoeffField p} (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (y : PolarisedDeformation.Pt A) (E' : PadicCoeffField p) (hy : ∀ a, y a ∈ E') (a : A.R) :
    ((pointToIntegers A y E' hy a : PadicHodge.OE E') : Qp p) = y a := rfl

end
end IntegralPointValues

theorem finPtEx (p : ℕ) [Fact p.Prime] : FinPtEx p := by
  intro E _ A y
  obtain ⟨F, hF, hyF⟩ := Classicality.CurvePointIntegral.ptInt p E A y inferInstance
  have hy : ∀ a, y a ∈ E ⊔ F := fun a => (le_sup_right : F ≤ E ⊔ F) (LocalLiftingRing.mem_coefficientRing_iff.1 (hyF a)).1
  refine ⟨E ⊔ F, IntegralPointValues.pointToIntegers A y (E ⊔ F) hy, le_sup_left,
    ⟨IntermediateField.finiteDimensional_sup E F, fun a => rfl⟩, fun o => ?_⟩
  rw [IntegralPointValues.pointToIntegers_val]
  exact y.commutes o

end PeriodModule
end
section

open scoped Matrix
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
namespace CompatibleEmbeddingRestriction
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem compatible_restrictEmbedding {E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E'] (h : E ≤ E') {δ : Γ p}
    {σ : Sg E'} (hc : Cmp δ σ) : Cmp δ (BaseCoefficientField.rs h σ) := fun a => hc (IntermediateField.inclusion h a)

end
end CompatibleEmbeddingRestriction

end PeriodModule
end
