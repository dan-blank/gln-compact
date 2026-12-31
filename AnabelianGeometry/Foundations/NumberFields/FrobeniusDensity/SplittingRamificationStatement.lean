import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace Nf0Spl

variable {K : Type} [Field K]

def FrobRel (H0 : Subgroup (HE.GK K)) (g : HE.GK K) (w : ValuationSubring (HE.Cl K)) : Prop :=
  (∀ a, g a ∈ w ↔ a ∈ w) ∧
    ∀ a ∈ w, w.valuation (g a - a ^ Nat.card (IsLocalRing.ResidueField
      (w.comap (algebraMap (IntermediateField.fixedField H0) (HE.Cl K))))) < 1

end Nf0Spl

def Nf0Spl : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (H0 H1 : Subgroup (HE.GK K)),
    IsOpen (H1 : Set (HE.GK K)) → H1 ≤ H0 → (∀ g ∈ H0, ∀ x ∈ H1, g * x * g⁻¹ ∈ H1) →
    ∀ T : Set (ValuationSubring K), T.Finite →
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → HE.below w ∉ T → ∀ g ∈ H0,
      Nf0Spl.FrobRel H0 g w → g ∈ H1) → H0 ≤ H1

end G
end PadicSections
