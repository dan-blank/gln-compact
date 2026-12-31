import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.Defs

noncomputable section

namespace PadicSections
namespace G

def ConstantExtensionIsFunctionField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (E₁ : Type) [Field E₁] [Finite E₁] (ι : E₁ →+* HE.Cl K'),
    (∀ x, ι x ∈ HE.kSet (K := K') p) →
    ∃ (K'' : Type) (_ : Field K'') (_ : Algebra E₁ K'') (ka : Type) (_ : Field ka) (_ : Finite ka)
      (_ : Algebra ka K''), B.IsFunField ka K'' ∧
    ∃ (M : IntermediateField K' (HE.Cl K')) (e : K'' ≃+* M) (ψ : HE.Cl K'' ≃+* HE.Cl K'),
      (∀ x : K'', ψ (algebraMap K'' (HE.Cl K'') x) = (e x : HE.Cl K')) ∧
      (∀ a : E₁, (e (algebraMap E₁ K'' a) : HE.Cl K') = ι a) ∧
      M ≤ IntermediateField.adjoin K' (HE.kSet (K := K') p) ∧ FiniteDimensional K' M ∧
      ∃ Ψ : HE.GK K'' ≃* M.fixingSubgroup, Continuous Ψ ∧
        ∀ (σ : HE.GK K'') (x : HE.Cl K''), ψ (σ x) = (Ψ σ : HE.GK K') (ψ x)

def ValuationRingsAboveFinsetFinite : Prop :=
  ∀ (K' : Type) [Field K'] (M : IntermediateField K' (HE.Cl K')), FiniteDimensional K' M →
    ∀ S : Set (ValuationSubring K'), S.Finite →
      {u : ValuationSubring M | u.comap (algebraMap K' M) ∈ S}.Finite

end G
end PadicSections
