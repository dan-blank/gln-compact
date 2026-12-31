import ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Induction.Defs
import ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Unipotent.RestrictedSystems
import ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Unipotent.ParabolicLinearAlgebra
import ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Induction.InStages
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.EF.Sh

variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem compactInd_in_stages {R : Type} [CommRing R] {T : Set (Pl K)} {J J' : Subgroup (GA K M)} (le : J' ≤ J)
    (hJ : IsCompactOpenSubgroupAt T J) (hJ' : IsCompactOpenSubgroupAt T J') (W₀ : Type) [AddCommGroup W₀] [Module R W₀] :
    Nonempty ((compactInductionFunctor R T J).obj (perm J J' W₀) ≅ (compactInductionFunctor R T J').obj (Rep.trivial R J' W₀)) :=
  LeviFactorOperator.stage (permRep J J' W₀) le hJ hJ' fun _ _ _ => rfl

end ArtinAllFieldsProofs.StrataBlockAnnihilation
