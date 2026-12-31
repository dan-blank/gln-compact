import GaussianModel.MaassForms.TwoLegs.Boxes.Basic

noncomputable section
namespace Maass.Legs.Box
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Finset MeasureTheory
open scoped Classical BigOperators

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {𝓜 : Matrices τ F Adic.Admissible L} {X X' X'' : Marked F L}
  {s δ e e' D D' : ℝ} {a c : F} {Q : F → Prop} {u : Dial L}

@[simps] def keep (X : Marked F L) (Q : F → Prop) : Marked F L where
  toFun a := if Q a then X a else ⊤
  finite := X.finite.subset fun a h e => h (by simp [e])
  neutral a := by split; exacts [X.neutral a, Class.top _]

theorem monotone_step (X : Marked F L) (s a) : Monotone (step 𝓜 X s a) := fun _ _ l =>
  sSup_le_sSup fun _ ⟨T, η, p, w, h⟩ => ⟨T, η, p, w.trans l, h⟩

theorem integrable_step (X : Marked F L) (s a D D') : IntervalIntegrable (fun t => rk (step 𝓜 X s a t)) volume D D' :=
  Monotone.intervalIntegrable fun _ _ l => rk_mono (monotone_step X s a l)

theorem exists_unmarked (X : Marked F L) : ∃ a, X a = ⊤ := by simpa using X.support.exists_notMem

variable (H : ExactLine 𝓜) (p : 0 < s)
include H p

theorem count_sub (m : X a = ⊤) : count 𝓜 X s D' - count 𝓜 X s D = ∫ t in D..D', rk (step 𝓜 X s a t) := by
  rw [← H.integral_step D p m, ← H.integral_step D' p m, intervalIntegral.integral_interval_sub_left (integrable_step ..) (integrable_step ..)]

theorem count_mono (l : D ≤ D') : count 𝓜 X s D ≤ count 𝓜 X s D' := (exists_unmarked X).elim fun _ m =>
  sub_nonneg.1 ((intervalIntegral.integral_nonneg l fun _ _ => rk_nonneg _).trans (count_sub H p m).ge)

end Maass.Legs.Box
