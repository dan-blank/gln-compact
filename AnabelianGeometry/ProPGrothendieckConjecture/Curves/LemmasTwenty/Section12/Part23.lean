import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Lemmas
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part01

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open Filter ProPGrothendieck.SurfaceActionWeightCriterion Multiplicative
open ProPGrothendieck.CurveTowers.O (eventually_not_pow_dvd_add_pow_mul exists_eq_mul_pow_of_pow_dvd_sub)
open ProPGrothendieck.CurveTowers.F (derivation_act_comm)
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_continuous_separating_finset {p : ℕ} [Fact p.Prime] {G I : Type} [Group G] [TopologicalSpace G] (𝓛 : Subgroup (G →* Multiplicative ℤ_[p])) (a b : I → G) (h : ∀ i, ∃ e ∈ 𝓛, Continuous e ∧ e (a i) ≠ e (b i)) (s : Finset I) :
    ∃ e ∈ 𝓛, Continuous e ∧ ∀ i ∈ s, toAdd (e (a i)) - toAdd (e (b i)) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, continuous_const, by simp⟩
  | insert j s _ ih =>
    obtain ⟨e, me, c, u⟩ := ih
    obtain ⟨f, mf, d, w⟩ := h j
    obtain ⟨m, o⟩ := (((insert j s).eventually_all).2 fun i n => eventually_not_pow_dvd_add_pow_mul (A := toAdd (e (a i)) - toAdd (e (b i))) (B := toAdd (f (a i)) - toAdd (f (b i)))
      ((Finset.mem_insert.1 n).symm.imp (u i) fun r : i = j => by rw [r]; exact sub_ne_zero.2 w) 0).exists
    refine ⟨e * f ^ p ^ m, mul_mem me (pow_mem mf _), c.mul (d.pow _), fun i n z => o i n ?_⟩
    convert dvd_zero _
    simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, toAdd_mul, toAdd_pow, nsmul_eq_mul, Nat.cast_pow] at z
    linear_combination z
end ProPGrothendieck.CurveTowers.T.L
