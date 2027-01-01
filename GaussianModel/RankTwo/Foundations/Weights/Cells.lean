import GaussianModel.RankTwo.Foundations.Weights.Basic

namespace RankTwoForms
open Filter Function

variable {P α : Type*}

theorem Bdd.exists_cells [Finite α] {f : α → P → ℝ} (b : ∀ k, Bdd (f k)) {ε : ℝ} (e : 0 < ε) :
    ∃ (n : ℕ) (c : P → Fin n), Surjective c ∧ ∀ y z, c y = c z → ∀ k, |f k y - f k z| < ε := by
  choose C b using b
  let c z k := ⌊f k z / ε⌋
  have : Finite (Set.range c) := (Set.Finite.pi' fun k => Set.finite_Icc ⌊-C k / ε⌋ ⌊C k / ε⌋).subset <| Set.range_subset_iff.2 fun z k => by
    obtain ⟨_, _⟩ := abs_le.1 (b k z)
    constructor <;> unfold c <;> gcongr
  obtain ⟨n, ⟨g⟩⟩ := Finite.exists_equiv_fin (Set.range c)
  refine ⟨n, _, g.surjective.comp Set.rangeFactorization_surjective, fun y z h k => ?_⟩
  have := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun (congrArg Subtype.val (g.injective h)) k)
  rwa [← sub_div, abs_div, abs_of_pos e, div_lt_one e] at this

namespace Weight
variable (w : Weight P) {s : α → Set P} {u : Finset α}

variable [Fintype α] (c : P → α)

theorem apply_cells (f : α → P → ℝ) : (w fun z => f (c z) z) = ∑ k, w.restrict {z | c z = k} (f k) := by
  classical simp [restrict_apply, ← map_sum, Set.indicator_apply]

theorem apply_comp (f : α → ℝ) : (w fun z => f (c z)) = ∑ k, w.prob {z | c z = k} * f k := by simpa using w.apply_cells c fun k _ => f k
end Weight
end RankTwoForms
