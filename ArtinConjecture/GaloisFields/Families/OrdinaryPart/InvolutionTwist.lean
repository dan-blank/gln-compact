import Mathlib
import ArtinConjecture.GaloisFields.Families.Statements.Defs
import ArtinConjecture.GaloisFields.Statements.Hypotheses.Compatibility
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Functoriality.SmallRank.PadicGroups.JacquetExponents.ContractingOperator
import Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import ArtinConjecture.GaloisFields.Statements.Hypotheses.HeckeCohomology
import ArtinConjecture.GaloisFields.Statements.CohomologyComparison.CountGenericTwist
import ArtinConjecture.GaloisFields.Statements.CochainOperators.WeylModuleLattices
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.HeckeModuleForm
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OrdinaryPartLine
open ArtinGalois.CohomologicalHeckeSystems renaming Fix → FixU

open ArtinGalois.Fam (inverseTransposeHom₄)

theorem th_mul {n : ℕ} {R : Type} [CommRing R] (g h : GL (Fin n) R) : inverseTransposeHom₄ (g * h) = inverseTransposeHom₄ g * inverseTransposeHom₄ h := by
  apply Units.ext
  show (((g * h)⁻¹ : GL (Fin n) R).val)ᵀ = (g⁻¹.val)ᵀ * (h⁻¹.val)ᵀ
  rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

theorem th_th' {n : ℕ} {R : Type} [CommRing R] (g : GL (Fin n) R) : inverseTransposeHom₄ (inverseTransposeHom₄ g) = g :=
  Units.ext (Matrix.transpose_transpose _)

def thHom (n : ℕ) (R : Type) [CommRing R] : GL (Fin n) R →* GL (Fin n) R := MonoidHom.mk' inverseTransposeHom₄ th_mul

theorem th_cont {x : LocalCorrespondence.LF} {n : ℕ} : Continuous (inverseTransposeHom₄ : x.G n → x.G n) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact Units.continuous_coe_inv.matrix_transpose
  · exact Units.continuous_val.matrix_transpose

def thIrr {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) : LocalCorrespondence.Irr x n where
  V := σ.V
  π := σ.π.comp (thHom n x.K)
  smooth a := (σ.smooth a).preimage th_cont
  irr := by
    let F : Subrepresentation (σ.π.comp (thHom n x.K)) ≃o Subrepresentation σ.π :=
      { toFun := fun S => ⟨S.toSubmodule, fun g v hv => by
            have := S.apply_mem_toSubmodule (thHom n x.K g) hv
            simpa [thHom, th_th'] using this⟩
        invFun := fun S => ⟨S.toSubmodule, fun g v hv => S.apply_mem_toSubmodule (thHom n x.K g) hv⟩
        left_inv := fun S => rfl
        right_inv := fun S => rfl
        map_rel_iff' := Iff.rfl }
    exact (OrderIso.isSimpleOrder_iff F).2 σ.irr

theorem thIrr_tw {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) : ArtinGalois.Fam.IsThTw σ (thIrr σ) :=
  ⟨LinearEquiv.refl ℂ σ.V, fun _ _ => rfl⟩

end ArtinGaloisProofs.OrdinaryPartLine
