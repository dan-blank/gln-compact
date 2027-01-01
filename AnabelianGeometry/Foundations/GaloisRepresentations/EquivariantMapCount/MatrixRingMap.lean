import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import AnabelianGeometry.Foundations.Curves.PicardTorsion.AutomorphismMatrix
noncomputable section
open Classical Polynomial
namespace PadicSections.G.EquivariantMatrixRingMap
open PadicSections.B PadicSections.G.ArtinSchreierPicard PadicSections.G.LocalCurveModels
variable {l : ℕ} [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (T : PicardTorsionBasis l Ω F)
theorem spec (ψ : Pic Ω F →+ Pic Ω F) (v : Fin T.w → ℚ_[l]) : ψ (T.b v) = T.b (mq T ψ v) := by
  rw [mq, Matrix.toLin'_apply]; exact map_b_eq_b_matrix_mulVec T ψ v
theorem ext' {A B : Module.End ℚ_[l] (Fin T.w → ℚ_[l])} (h : ∀ v, T.b (A v) = T.b (B v)) : A = B := by
  have := matrix_eq_of_torsion_basis_mulVec_eq T (LinearMap.toMatrix' A) (LinearMap.toMatrix' B) (fun v => by
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]; exact h v)
  exact LinearMap.toMatrix'.injective this
theorem comp (f g : Pic Ω F →+ Pic Ω F) : mq T (f.comp g) = mq T f * mq T g :=
  ext' T fun v => by rw [← spec T (f.comp g), Module.End.mul_apply, ← spec T f, ← spec T g, AddMonoidHom.comp_apply]
theorem one : mq T (AddMonoidHom.id (Pic Ω F)) = 1 :=
  ext' T fun v => by rw [← spec T, Module.End.one_apply, AddMonoidHom.id_apply]
def identityAut : ConstantPreservingAut₃ Ω F := ⟨1, fun c => ⟨c, rfl⟩, fun c => ⟨c, rfl⟩⟩
theorem push_eq (s t : ConstantPreservingAut₃ Ω F) (h : t.σ = s.σ) : Pic.push t = Pic.push s := by
  rw [pic_push_of_eq_mul s identityAut t (by rw [h]; exact (mul_one _).symm), pic_push_of_eq_one identityAut rfl]; rfl
theorem pow_ex (ζ : ConstantPreservingAut₃ Ω F) (n : ℕ) : ∃ u : ConstantPreservingAut₃ Ω F, u.σ = ζ.σ ^ n ∧ mq T (Pic.push u) = mq T (Pic.push ζ) ^ n := by
  induction n with
  | zero => exact ⟨identityAut, rfl, by rw [pic_push_of_eq_one identityAut rfl, one, pow_zero]⟩
  | succ n ih =>
    obtain ⟨u, hu, hm⟩ := ih
    refine ⟨constAutMul ζ u, by rw [pow_succ', ← hu]; rfl, ?_⟩
    rw [pic_push_of_eq_mul ζ u (constAutMul ζ u) rfl, comp, hm, pow_succ']
theorem push_pow (ζ t : ConstantPreservingAut₃ Ω F) (n : ℕ) (h : t.σ = ζ.σ ^ n) : mq T (Pic.push t) = mq T (Pic.push ζ) ^ n := by
  obtain ⟨u, hu, hm⟩ := pow_ex T ζ n
  rw [push_eq u t (h.trans hu.symm), hm]
end PadicSections.G.EquivariantMatrixRingMap
