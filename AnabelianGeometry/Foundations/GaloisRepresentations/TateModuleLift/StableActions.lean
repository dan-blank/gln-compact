import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleLift.Subspace
import AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleLift.Statements
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section L
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem map_torsion_basis_eq_matrix_apply (hTM : ArtinSchreierPicard.TM) (T : PicardTorsionBasis l Ω F) (f : Pic Ω F →+ Pic Ω F) (v : Fin T.w → ℚ_[l]) :
    f (T.b v) = T.b (mq T f v) := by
  have h := (hTM l Ω F T).1 T.w (f.comp T.b) (fun v hv => by
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, (T.ker v).2 hv, map_zero])
  have hs := epsilon_spec (p := fun N : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, f (T.b v) = T.b (N *ᵥ v))
    (by obtain ⟨N, hN, -⟩ := h; exact ⟨N, hN⟩)
  unfold mq
  rw [Matrix.toLin'_apply]
  exact hs v

end L
end PadicSections.G.LocalCurveModels
