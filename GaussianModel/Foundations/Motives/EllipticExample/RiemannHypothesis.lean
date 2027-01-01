import GaussianModel.Foundations.Statement.EllipticGaloisExtensions
import GaussianModel.Foundations.Motives.Arithmetic.Angles
import GaussianModel.Foundations.Motives.EllipticExample.Main
import GaussianModel.Foundations.Motives.EllipticExample.LocalFactors
import GaussianModel.Foundations.Motives.EllipticExample.EulerProducts

noncomputable section
namespace GaussianFoundations.Motives.Series
open Polynomial Filter Topology NumberField
open Statement (GaloisPower EllipticPower EllipticZeros)

section
variable (W : WeierstrassCurve ℤ) {p : ℕ} [hp : Fact p.Prime] (d : ¬(p : ℤ) ∣ W.Δ)
include d

theorem trace_eq : frobeniusTrace W p = p - count (W.map (Int.castRingHom (ZMod p))) := by
  have := card_point (W.map (Int.castRingHom (ZMod p))) (by simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using d)
  rw [frobeniusTrace]; erw [this]; push_cast; ring

theorem hasse_good : Hasse p (1 - C ((p : ℤ) - count (W.map (Int.castRingHom (ZMod p)))) * X + C (p : ℤ) * X ^ 2) := by
  have h : ((p : ℤ) - count (W.map (Int.castRingHom (ZMod p)))) ^ 2 ≤ 4 * p := by
    rcases eq_or_ne p 2 with rfl | n
    · have : count (W.map (Int.castRingHom (ZMod 2))) ≤ 4 := (Finite.card_subtype_le _).trans (by simp)
      generalize count (W.map (Int.castRingHom (ZMod 2))) = n at *; interval_cases n <;> norm_num
    · exact trace_eq W d ▸ hasse hp.1 n d
  generalize (p : ℤ) - count (W.map (Int.castRingHom (ZMod p))) = t at *
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w ^ 2 = 4 * p - t ^ 2 := ⟨_, Real.sq_sqrt (sub_nonneg.2 (mod_cast h))⟩
  refine ⟨⟨t / 2, w / 2⟩, ⟨t / 2, -w / 2⟩, ?_, ?_, ?_⟩
  iterate 2 rw [Complex.norm_def, Complex.normSq_mk]; gcongr; linarith
  have a : (t : ℂ) = ⟨t / 2, w / 2⟩ + ⟨t / 2, -w / 2⟩ := by apply Complex.ext <;> simp; ring
  have b : ((p : ℤ) : ℂ) = ⟨t / 2, w / 2⟩ * ⟨t / 2, -w / 2⟩ := by apply Complex.ext <;> simp <;> linarith
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, map_C, map_X, Int.coe_castRingHom]
  rw [a, b, C_add, C_mul]; ring
end

end GaussianFoundations.Motives.Series
