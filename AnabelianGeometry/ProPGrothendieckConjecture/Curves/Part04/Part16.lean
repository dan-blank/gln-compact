import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.F
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion Multiplicative
open AbsoluteGrothendieck.L0 (Qb)

theorem xa_appr {p : ℕ} [Fact p.Prime] {M : Type} [Monoid M] {z : M} {m : ℕ} (hz : z ^ p ^ m = 1) (a b : ℤ_[p]) :
    z ^ (a + b).appr m = z ^ a.appr m * z ^ b.appr m := by
  have h : ∀ c : ℤ_[p], ((c.appr m : ℕ) : ZMod (p ^ m)) = PadicInt.toZModPow m c := fun _ => rfl
  rw [← pow_add]
  refine pow_eq_pow_of_modEq ?_ hz
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, h, h, h, map_add]

theorem xa_small {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] (v : AbsoluteValue F ℝ)
    (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (C : ℝ) : ∀ᶠ m in atTop, v (p : F) ^ m * C < 1 := by
  have h1 : v (p : F) < 1 := by
    rw [← map_natCast (algebraMap (Qb p) F), hc, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg _) h1).mul_const C
  rw [zero_mul] at this
  exact this.eventually (gt_mem_nhds one_pos)

end ProPGrothendieck.CurveTowers.F
