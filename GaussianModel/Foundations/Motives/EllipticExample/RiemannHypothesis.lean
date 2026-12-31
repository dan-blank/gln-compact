import GaussianModel.Foundations.Statement.EllipticGaloisExtensions
import GaussianModel.Foundations.Motives.Arithmetic.Angles
import GaussianModel.Foundations.Motives.EllipticExample.Main
import GaussianModel.Foundations.Motives.EllipticExample.LocalFactors
import GaussianModel.Foundations.Motives.EllipticExample.EulerProducts

noncomputable section
namespace GaussianFoundations.Motives.Series
open Polynomial Filter Topology NumberField
open Statement (GaloisPower EllipticPower EllipticZeros)

theorem agree {f g : ℂ → ℂ} {a b : ℝ} (l : a ≤ b) (hf : MeromorphicOn f {s | a < s.re}) (hg : MeromorphicOn g {s | a < s.re})
    (e : ∀ s : ℂ, b < s.re → f s = g s) {s : ℂ} (h : a < s.re) (x : ContinuousAt f s) (y : ContinuousAt g s) : f s = g s := by
  have o : {s : ℂ | b < s.re} ∈ 𝓝 ((b : ℂ) + 1) := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  have i : (b : ℂ) + 1 ∈ {s : ℂ | a < s.re} := by simp; linarith
  have t := (hf.sub hg).meromorphicOrderAt_eq_top_of_isPreconnected (convex_halfSpace_re_gt a).isPreconnected i h <|
    meromorphicOrderAt_eq_top_iff.2 <| nhdsWithin_le_nhds <| mem_of_superset o fun s h => sub_eq_zero.2 (e s h)
  exact sub_eq_zero.1 <| tendsto_nhds_unique ((x.sub y).mono_left (nhdsWithin_le_nhds (s := {s}ᶜ)))
    (tendsto_const_nhds.congr' (EventuallyEq.symm (meromorphicOrderAt_eq_top_iff.1 t)))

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

theorem values : frobeniusTrace ⟨0, -1, 1, 0, 0⟩ 7 = -2 ∧ frobeniusTrace ⟨0, -1, 1, 0, 0⟩ 13 = 4 := by
  have := Fact.mk Nat.prime_seven
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  rw [trace_eq _ (by decide), trace_eq _ (by decide)]
  simp only [count, WeierstrassCurve.Affine.equation_iff, Nat.card_eq_fintype_card]
  decide +kernel

end GaussianFoundations.Motives.Series
