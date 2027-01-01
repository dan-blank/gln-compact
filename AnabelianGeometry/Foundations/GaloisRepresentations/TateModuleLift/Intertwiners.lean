import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleLift.StableActions
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section L
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem eq_zero_of_torsion_points_eq_zero (T : PicardTorsionBasis l Ω F) (v : Fin T.w → ℚ_[l]) (h : ∀ n : ℕ, T.b (((l : ℚ_[l]) ^ n)⁻¹ • v) = 0) : v = 0 := by
  have hlne : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  funext i
  by_contra hne
  have hpos : 0 < ‖v i‖ := norm_pos_iff.2 hne
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (Padic.norm_p_lt_one (p := l))
  have h1 := (T.ker _).1 (h n) i
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, norm_pow] at h1
  have hl0 : 0 < ‖(l : ℚ_[l])‖ ^ n := pow_pos (norm_pos_iff.2 hlne) n
  rw [inv_mul_le_iff₀ hl0, mul_one] at h1
  linarith

end L
end PadicSections.G.LocalCurveModels
