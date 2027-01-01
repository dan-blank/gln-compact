import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.LatticeTransfer.MatrixMap
import AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.RankBound
import AnabelianGeometry.Foundations.Curves.FrobeniusTorsion.Coordinates
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)
theorem pic_push_injective {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (s : ConstantPreservingAut₃ Ω F) : Function.Injective (Pic.push s) := by
  intro x y h
  have hx := PicZeroTorsionCoordinates.pic_push_inv s.inv x
  have hy := PicZeroTorsionCoordinates.pic_push_inv s.inv y
  have e : s.inv.inv = s := by cases s; rfl
  rw [e] at hx hy
  rw [← hx, ← hy, h]
theorem eq_zero_of_matrix_push_eq_zero {l : ℕ} [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (T : PicardTorsionBasis l Ω F) (s : ConstantPreservingAut₃ Ω F)
    (v : Fin T.w → ℚ_[l]) (h : mq T (Pic.push s) v = 0) : v = 0 := by
  funext i
  have hb : ∀ n : ℕ, T.b (((l : ℚ_[l]) ^ n)⁻¹ • v) = 0 := by
    intro n
    apply pic_push_injective s
    rw [torsionBasisMatrixStatement_holds l Ω F T (Pic.push s), LinearMap.map_smul, h, smul_zero, map_zero, map_zero]
  by_contra hne
  have hpos : 0 < ‖v i‖ := norm_pos_iff.2 hne
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (‖v i‖)⁻¹ (ArtinSchreierPicard.one_lt_prime_real₂ (l := l))
  have h1 := (T.ker _).1 (hb r) i
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, ArtinSchreierPicard.padic_norm_prime_pow₂, inv_inv] at h1
  have h2 := mul_lt_mul_of_pos_right hr hpos
  rw [inv_mul_cancel₀ hpos.ne'] at h2
  linarith
end PadicSections.G.LocalCurveModels
