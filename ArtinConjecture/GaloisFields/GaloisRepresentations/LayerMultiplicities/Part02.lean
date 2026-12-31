import ArtinConjecture.GaloisFields.GaloisRepresentations.LayerMultiplicities.Part01
import ArtinConjecture.GaloisFields.AutomorphicForms.InductionLocalGlobal.PlacesAbovePrime
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.layerMult
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par DworkFamily.St
open LocalCorrespondence (lf)

theorem mult_res_same (hS : LocalCorrespondence.LocalDataNonempty) {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) {n : ℕ} (V : LocalCorrespondence.WD x n) (U U' : LocalCorrespondence.WD y n)
    (hU : LocalCorrespondence.WD.IsRes e V U) (hU' : LocalCorrespondence.WD.IsRes e V U') (μ : y.W →* ℂˣ) : mult U μ = mult U' μ :=
  ArtinGaloisProofs.e_e51.mult_res_cast e (fun t => (hS.2.1 x y e t).exists) rfl rfl rfl V V U U' 1 (fun w => by simp) hU hU' μ

theorem img_mul {x : LocalCorrespondence.LF} (j : Qb →+* x.Kb) {g h : x.W} {γ δ : AbsGaloisRat} (hg : ∀ z, j (γ z) = g.1.1 (j z))
    (hh : ∀ z, j (δ z) = h.1.1 (j z)) : ∀ z, j ((γ * δ) z) = (g * h).1.1 (j z) := by
  intro z
  rw [AlgEquiv.mul_apply, hg, hh]; rfl

theorem img_inv {x : LocalCorrespondence.LF} (j : Qb →+* x.Kb) {g : x.W} {γ : AbsGaloisRat} (hg : ∀ z, j (γ z) = g.1.1 (j z)) :
    ∀ z, j (γ⁻¹ z) = (g⁻¹).1.1 (j z) := by
  intro z
  apply g.1.1.injective
  rw [← hg]
  simp only [Subgroup.coe_inv, Prod.fst_inv, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]

theorem open_mul {x : LocalCorrespondence.LF} (μ α : x.W →* ℂˣ) (hμ : IsOpen {g | μ g = 1}) (hα : IsOpen {g | α g = 1}) :
    IsOpen {g | (μ * α) g = 1} := by
  have h1 : IsOpen ((μ.ker ⊓ α.ker : Subgroup x.W) : Set x.W) := by
    show IsOpen ({g | μ g = 1} ∩ {g | α g = 1})
    exact hμ.inter hα
  have h2 : μ.ker ⊓ α.ker ≤ (μ * α).ker := fun g hg => by
    simp only [Subgroup.mem_inf, MonoidHom.mem_ker] at hg ⊢
    simp [hg.1, hg.2]
  exact Subgroup.isOpen_mono h2 h1

end ArtinGaloisProofs.layerMult
