import Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.SegmentsOfCharacters
import Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilGroupEmbedding
import ArtinConjecture.GaloisFields.Families.Statements.Defs
import ArtinConjecture.GaloisFields.Statements.Hypotheses.Compatibility
import ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeries.Reordering

open NumberField Matrix
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinGaloisProofs.PrincipalSeriesConstituent
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem det_cont : Continuous fun g : x.G 1 => GeneralLinearGroup.det g :=
  Units.continuous_iff.2 ⟨by
    show Continuous fun g : x.G 1 => g.val.det
    exact Units.continuous_val.matrix_det, by
    show Continuous fun g : x.G 1 => ((g⁻¹ : x.G 1)).val.det
    exact Units.continuous_coe_inv.matrix_det⟩

theorem stab_open (c : x.Kˣ →* ℂˣ) (hc : IsOpen {z | c z = 1}) (a : ℂ) :
    IsOpen {g : x.G 1 | (c (GeneralLinearGroup.det g) : ℂ) * a = a} := by
  by_cases h0 : a = 0
  · have : {g : x.G 1 | (c (GeneralLinearGroup.det g) : ℂ) * a = a} = Set.univ :=
      Set.eq_univ_of_forall fun g => by show _ * a = a; rw [h0, mul_zero]
    rw [this]
    exact isOpen_univ
  · have : {g : x.G 1 | (c (GeneralLinearGroup.det g) : ℂ) * a = a} =
        (fun g : x.G 1 => GeneralLinearGroup.det g) ⁻¹' {z | c z = 1} := Set.ext fun g =>
      (mul_eq_right₀ h0).trans Units.val_eq_one
    rw [this]
    exact hc.preimage det_cont

@[reducible] def chi (c : x.Kˣ →* ℂˣ) (hc : IsOpen {z | c z = 1}) : LocalCorrespondence.Irr x 1 where
  V := ℂ
  π :=
    { toFun := fun g => (c (GeneralLinearGroup.det g) : ℂ) • LinearMap.id
      map_one' := by ext; simp
      map_mul' := fun g h => by ext; simp [mul_comm] }
  smooth a := stab_open c hc a
  irr :=
    { exists_pair_ne := ⟨⊥, ⊤, fun h => one_ne_zero (α := ℂ)
        ((Submodule.mem_bot ℂ).1 (show (1 : ℂ) ∈ (⊥ : Submodule ℂ ℂ) from
          (show (⊥ : Submodule ℂ ℂ) = ⊤ from congrArg Subrepresentation.toSubmodule h) ▸ Submodule.mem_top))⟩
      eq_bot_or_eq_top := fun S => (eq_bot_or_eq_top S.toSubmodule).imp
        (fun h => Subrepresentation.toSubmodule_injective h) (fun h => Subrepresentation.toSubmodule_injective h) }

end ArtinGaloisProofs.PrincipalSeriesConstituent
