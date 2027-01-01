import ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
import ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.PlacesAbove
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
set_option autoImplicit false
open scoped NumberField
open NumberField DworkFamily.St ArtinGalois.Data

noncomputable section
namespace ArtinGaloisProofs.StepHodgeTateTransfer

variable {p : ℕ} [Fact p.Prime]

theorem resSpec (j : Qb →+* Ql p) (γ : Γ p) (x : Qb) : j (res j γ x) = γ (j x) :=
  letI := j.toAlgebra
  AlgEquiv.restrictNormal_commutes (γ.restrictScalars ℚ) Qb x

def cj (γ : Γ p) (j : Qb →+* Ql p) : Qb →+* Ql p := γ.toRingEquiv.toRingHom.comp j

theorem conjEmbedding_apply₂ (γ : Γ p) (j : Qb →+* Ql p) (x : Qb) : cj γ j x = γ (j x) := rfl

theorem ind_conjEmbedding₂ (γ : Γ p) {j : Qb →+* Ql p} {P : Ideal Zb} (h : Ind j P) : Ind (cj γ j) P := by
  intro x
  have e : ‖γ (j (x : Qb))‖ = ‖j (x : Qb)‖ := (spectralNorm_eq_of_equiv γ (j x)).symm
  rw [h x, conjEmbedding_apply₂, e]

theorem res_conjEmbedding₃ (γ : Γ p) (j : Qb →+* Ql p) (g : Γ p) : res (cj γ j) (γ * g * γ⁻¹) = res j g := by
  ext y
  apply (cj γ j).injective
  rw [resSpec, conjEmbedding_apply₂, conjEmbedding_apply₂, resSpec]
  simp only [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]

end ArtinGaloisProofs.StepHodgeTateTransfer
