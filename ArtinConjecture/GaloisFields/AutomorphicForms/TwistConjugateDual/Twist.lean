import ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.FiniteOrderCharacterForm
import ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.ChangeOfVariable
import Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical Topology Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8B_tw
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal IsFrob)
open LocalCorrespondence (lf)
open ArtinGalois.Fam (Tw IsAlmostSphericalCuspForm Lies HasEmbeddingParameter)

variable {K : Fld} [NumberField K] {η : Gal K →* ℂˣ} {n : ℕ} {φ φ' : RamanujanSelberg.G K n → ℂ}

theorem ex_lies (v : RamanujanSelberg.Pl K) : ∃ P, Lies P v := by
  haveI := v.isMaximal
  haveI : Algebra.IsIntegral (𝓞 K) Zb := ⟨fun x => (x.isIntegral).tower_top⟩
  obtain ⟨P, hP, ho⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) v.asIdeal
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 K) Zb)]; exact bot_le)
  exact ⟨P, hP, ho⟩

def twIrr {x : LocalCorrespondence.LF} {m : ℕ} (σ : LocalCorrespondence.Irr x m) (χ : x.Kˣ →* ℂˣ) (hc : IsOpen {g : x.G m | χ (GeneralLinearGroup.det g) = 1}) :
    LocalCorrespondence.Irr x m where
  V := σ.V
  π :=
    { toFun := fun g => (χ (GeneralLinearGroup.det g) : ℂ) • σ.π g
      map_one' := by simp
      map_mul' := fun g h => by
        simp only [map_mul, Units.val_mul]
        refine LinearMap.ext fun a => ?_
        simp [smul_smul, mul_comm] }
  smooth a := by
    let S : Subgroup (x.G m) :=
      { carrier := {g | ((χ (GeneralLinearGroup.det g) : ℂ) • σ.π g) a = a}
        one_mem' := by simp
        mul_mem' := fun {g h} hg hh => by
          simp only [Set.mem_setOf_eq, LinearMap.smul_apply, map_mul, Units.val_mul, Module.End.mul_apply] at hg hh ⊢
          rw [mul_smul, ← map_smul, hh, hg]
        inv_mem' := fun {g} hg => by
          simp only [Set.mem_setOf_eq, LinearMap.smul_apply, map_inv, Units.val_inv_eq_inv_val] at hg ⊢
          conv_lhs => rw [← hg]
          rw [map_smul, smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul, ← Module.End.mul_apply,
            ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] }
    refine Subgroup.isOpen_of_mem_nhds S (g := 1) (Filter.mem_of_superset
      ((hc.inter (σ.smooth a)).mem_nhds ⟨by simp, by simp⟩) fun g ⟨h1, h2⟩ => ?_)
    show ((χ (GeneralLinearGroup.det g) : ℂ) • σ.π g) a = a
    rw [LinearMap.smul_apply, show χ (GeneralLinearGroup.det g) = 1 from h1, Units.val_one, one_smul]
    exact h2
  irr := by
    haveI := σ.irr
    refine (OrderIso.isSimpleOrder_iff (β := Subrepresentation σ.π)
      { toFun := fun S => ⟨S.toSubmodule, fun g v hv => by
          have := S.toSubmodule.smul_mem ((χ (GeneralLinearGroup.det g) : ℂ))⁻¹ (S.apply_mem_toSubmodule g hv)
          simpa [smul_smul] using this⟩
        invFun := fun S => ⟨S.toSubmodule, fun g v hv => S.toSubmodule.smul_mem _ (S.apply_mem_toSubmodule g hv)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }).2 σ.irr

end ArtinGaloisProofs.F8B_tw
