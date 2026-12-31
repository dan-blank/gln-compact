import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part16

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.K
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
theorem eventually_prime_pow_logDeriv_lt {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖)
    {L : IntermediateField (Qb p) F} {s : F} (hs : IsSmoothWithCoordinate v D L s) {ρ : ℝ} (r : 0 < ρ) : ∀ᶠ m in atTop, ∀ w ∈ L, w ≠ 0 → v (p ^ m * D w / w) < ρ := (xa_small v hc (v (D s) / ρ)).mono fun m hm w hw h0 => by
  have := (hs.2.2.2.2 w hw).2
  rw [← mul_div_assoc, div_lt_one r] at hm
  rw [map_div₀, map_mul, map_pow, mul_div_assoc]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (v.nonneg _) _)) hm
  rwa [div_le_iff₀' (v.pos h0)]
end ProPGrothendieck.CurveTowers.T.K
