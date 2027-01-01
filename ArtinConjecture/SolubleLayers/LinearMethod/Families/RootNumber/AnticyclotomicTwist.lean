import ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.AlgebraicTwists
import ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.Reciprocity
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.UniversalTwists
import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CompletedLocalRing
import ArtinConjecture.SolubleLayers.Lagrangians.Identities
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import ArtinConjecture.SolubleLayers.Algebra.Normality.LocalCompletion
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
import ArtinConjecture.SolubleLayers.SelmerGroups.Bundles.Character
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FunctionalEquation.Sequences
import ArtinConjecture.SolubleLayers.LinearMethod.Families.FunctionalEquation.TameInertiaGenerator
import ArtinConjecture.SolubleLayers.ZetaCocycles.Weil
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems

noncomputable section
namespace ArtinSoluble.L.Fam.RootNumber₂
open Filter Topology Function FamilyFunctionalEquation
open Z (Form IsFieldSeq IsSetSeq IsPadicAvatar₂ los los_eventually_forall ofRoots almostAll)
open ArtinGalois.Z (epsF)
open C.Zeta (pl grp)
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {t : Bool} {k : GQ → ℤ} {π π₁ : Form} {v : QPlace} {χ : GQ → ℂ_[p]}
  {w : Place p} {S : Set (Place p)}

theorem mul_mem_F₀ {a b} : a * b ∈ grp B.F₀ ↔ (a ∈ grp B.F₀ ↔ b ∈ grp B.F₀) := Subgroup.mul_mem_iff_of_index_two
  ((Subgroup.index_comap_of_surjective _ (f := (toAbsoluteGalois p).toMonoidHom) fun g => ⟨ofAbsGaloisRat p g, by simp⟩).symm.trans B.index_E₀)

theorem ofAbsGaloisRat_mem {g} : ofAbsGaloisRat p g ∈ B.E₀ ↔ g ∈ grp B.F₀ := show toAbsoluteGalois p (ofAbsGaloisRat p g) ∈ grp B.F₀ ↔ _ by rw [toAbsGaloisRat_ofAbsGaloisRat]



end ArtinSoluble.L.Fam.RootNumber₂
