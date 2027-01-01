import GaussianModel.RankTwo.SecondReduction.PascalLine.TangentLine.StandardCoordinates
import GaussianModel.RankTwo.SecondReduction.PascalLine.Defs
import GaussianModel.RankTwo.BaseField.Covers.CoverOfIntegers
import GaussianModel.Foundations.Motives.Crossings.Main
import GaussianModel.Foundations.Motives.GaloisCurves.Places
import GaussianModel.MaassForms.Congruence.Isogenies.Covers.GaloisGroupInvariance
import GaussianModel.RankTwo.Square.Kernels.Existence
import GaussianModel.Foundations.Moduli.Integers.TripodFamilies

noncomputable section
namespace RankTwoForms.Integers.Pascal
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Moduli GaussianFoundations.Moduli.Tripod GaussianFoundations.Places Lin.Sub Set Filter Tangent
variable {L : Lin} [World L] [Sheaves L] [Places L] {ε : ℝ}

theorem Tangent.exists_starts (c : SmoothCurve L) (p : 0 < ε) : ∃ (N : ℕ) (W : Rough L (Fin (N + 1))), Starts W 0 ∧ W.In c.Alg ∧
    (∀ (Ω : Lin) [Tensor Ω] (x : c.Valued Ω), Moved c x → (W.map (x ·)).Near ε) ∧ ∀ᶠ s in c.stages, W.Close ε (c.tripod s c.self) := by
  obtain ⟨γ, g, _, close⟩ := close_of_ranks p
  obtain ⟨η, e, small⟩ := exists_pos_mul_lt (lt_min g p) 8; rw [lt_min_iff] at small
  have l : η ≤ γ := by linarith
  obtain ⟨δ, d, unit⟩ := exists_unit e; have d' := lt_min d one_pos
  obtain ⟨s, valid, near, cauchy⟩ := (c.eventually_validStage.and ((eventually_near_value c d').and ((moved_self c).cauchy δ d).curry)).exists
  have : Nonempty (Fin s.n × Fin s.k × Fin s.k) := ⟨⟨0, valid.n⟩, ⟨0, valid.k⟩, 0, valid.k⟩
  have alg := c.alg_tripod s
  dsimp only at cauchy; generalize c.tripod s c.self = V at *
  have v : V.Near (min δ 1) := near L c.self (moved_self c)
  have u : |exc (V.A 1) V.zero / V.unit - 1| ≤ δ := by
    simpa [v.step_A] using (v.rk_step (t := 1) d' (one_le_inv_iff₀.2 ⟨d', by simp⟩) 0 0).trans (min_le_left ..)
  obtain ⟨v, keep⟩ := unit (v.of_le d' (by simp)) u
  obtain ⟨N, U, one, hU, aU, le, like, value⟩ := exists_times c v.1 alg
  have app {M : Type} [AddCommGroup M] (y : Unit → M) : (coord (0 : Fin (N + 1))).app y 0 = y () := by simp [coord, Function.extend_def]
  obtain ⟨W, zero, same, first, w, aW, like', bound⟩ := exists_project c (H := .map (coord 0) ⊤) hU aU (by in_class) (by in_class)
    (bot_unique fun _ ⟨k, h⟩ => by
      obtain ⟨y, -, rfl⟩ := Lin.Sub.mem_map.1 h
      simp [show y = 0 from funext fun _ => by simpa [app, funext_iff] using k]) le
    (by
      rw [rk_map_eq fun y _ h => funext fun _ => (app y).symm.trans (congrFun h 0), ← hU.step_A]
      exact (value c.self _).trans (by simpa using (congrArg (exc · V.zero / exc (V.A 1) V.zero) (v.step_A 1)).trans (div_self v.unit_pos.ne'))) e
  replace like t := (like t).trans (like' t)
  have n : W.Near η := ⟨w, fun t x a y b z => by
    have k := (like t).rk_step v.1 w (p := (t, a, b)) le_rfl
    rw [add_zero, zero_mul, abs_nonpos_iff, sub_eq_zero] at k
    exact (congrArg (|· - _|) k).ge.trans (v.2 t x a y b z)⟩
  refine ⟨N, W, ⟨zero, same.trans one, first⟩, aW, fun Ω _ x m => near_value x (n.of_le e (by linarith)) aW fun t ht a ha b hb => ?_,
    cauchy.mono fun s h => close ((keep h).mono e l) (n.of_le e l) ((keep h).right.of_le e l) fun τ _ => ?_⟩
  · have sub : Icc 0 ε⁻¹ ⊆ Icc 0 η⁻¹ := by gcongr; linarith
    have k := (abs_le.1 ((unit ((near Ω x m).of_le d' (by simp)) u).1.2 t (sub ht) a (sub ha) b (sub hb))).2
    grw [same, one, div_one, excess_le_rk₂, bound, value]
    exact (add_le_add_left (sub_le_iff_le_add.1 k) _).trans (by linarith)
  rw [← ranks_swap v.1 h.right.1, ← ranks_swap w h.right.1]
  exact (like _ h.right.1 _ le_rfl).trans (by simpa using g.le)

end RankTwoForms.Integers.Pascal
