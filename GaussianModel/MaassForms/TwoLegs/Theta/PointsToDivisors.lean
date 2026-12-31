import GaussianModel.MaassForms.TwoLegs.ExactSolutions.Defs
import GaussianModel.MaassForms.Line.Interpolation.CellLists
import GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section
namespace Maass.Legs.Theta
open GaussianFoundations GaussianFoundations.Galois Filter Topology Finset Line

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {𝓜 : Matrices τ F Adic.Admissible L} (E : ExactLine 𝓜)
  (T : Polys 𝓜) {d e : F →₀ ℝ} {S Y Y' : L.Sub Unit} {X : Marked F L} {s c : ℝ}
include E

theorem K_anti (h : d ≤ e) : T.K e ≤ T.K d := by rw [← sup_eq_right.2 h, E.K_sup]; exact inf_le_left

theorem inf_le_K (p : 0 ≤ d) : T.K 0 ⊓ (d.support.inf fun a => T.K (.single a (d a))) ≤ T.K d := by
  classical
  have (I : Finset F) : ∃ e : F →₀ ℝ, 0 ≤ e ∧ (∀ a ∈ I, d a ≤ e a) ∧ T.K 0 ⊓ (I.inf fun a => T.K (.single a (d a))) = T.K e := by
    induction I using Finset.induction with
    | empty => exact ⟨0, by simp⟩
    | insert a I _ h =>
      obtain ⟨e, p, l, h⟩ := h
      exact ⟨.single a (d a) ⊔ e, le_sup_of_le_right p, by simp +contextual [l], by rw [E.K_sup, ← h, inf_insert, inf_left_comm]⟩
  obtain ⟨e, q, l, h⟩ := this d.support
  exact h ▸ K_anti E T fun a => if z : d a = 0 then z.trans_le (q a) else l a (by simpa)

theorem excess_le_sum_support (p : 0 ≤ d) (l : S ≤ T.K 0) (y : On T.sitesᶜ Y) :
    exc S (T.K d ⊔ Y) ≤ ∑ a ∈ d.support, exc S (T.K (.single a (d a)) ⊔ Y) := by
  have o := E.on_K T
  grw [← inf_le_K E T p, inf_sup_indep (by sites) (by sites), excess_inf_le₂, finsetInf_sup_indep (fun _ => o _) y, excess_finsetInf_le₇,
    excess_eq_zero₂.2 (le_sup_of_le_left l), zero_add]

theorem sols_le (p : 0 ≤ d) (y : On T.sitesᶜ Y) (h : ∀ a, d a ≠ 0 → d a ≤ s ∧ X a = Y) : T.sols X s ≤ T.K d ⊔ Y := by
  refine excess_eq_zero₂.1 (le_antisymm ((excess_le_sum_support E T p inf_le_left y).trans (sum_eq_zero fun a m => excess_eq_zero₂.2 ?_).le) (exc_nonneg ..))
  obtain ⟨l, rfl⟩ := h a (by simpa using m)
  by_cases t : X a = ⊤
  · simp [t]
  · exact inf_le_of_right_le ((inf_le (X.mem_support.2 t)).trans (sup_le_sup_right (K_anti E T (by simpa)) _))

theorem count_sub (p : 0 < s) {a b : ℝ} (l : a ≤ b) : count 𝓜 X s b - count 𝓜 X s a ∈ Set.Icc 0 (b - a) := by
  obtain ⟨x, n⟩ := X.support.exists_notMem
  replace n : X x = ⊤ := by simpa using n
  have m : Monotone fun t => rk (step 𝓜 X s x t) := fun _ _ l =>
    rk_mono (sSup_le_sSup fun _ ⟨T, η, a, b, c⟩ => ⟨T, η, a, b.trans l, c⟩)
  rw [← E.integral_step a p n, ← E.integral_step b p n, intervalIntegral.integral_interval_sub_left m.intervalIntegrable m.intervalIntegrable]
  exact ⟨intervalIntegral.integral_nonneg l (by simp), by
    simpa using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) l m.intervalIntegrable intervalIntegrable_const fun _ _ => rk_le_one _⟩

end Maass.Legs.Theta
