import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Annulus
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.BoundedFunctions
noncomputable section
open Filter Topology IsUltrametricDist
namespace ArtinSoluble.L
open Chars
variable {C V : Type} [NontriviallyNormedField C] [CompleteSpace C] [NormedAddCommGroup V] [NormedSpace C V] [IsUltrametricDist V]
namespace BoundedVanishing

variable [IsUltrametricDist C]

theorem strassmann_circle {ι : Type} (s : Finset ι) {r ρ : ℝ} (r0 : r ≠ 0) (ρ0 : 0 ≤ ρ) (lo : ℤ) {a : ℤ → C} {x : ι → C} (inj : x.Injective)
    (h : ∀ i ∈ s, ‖x i‖ = r ∧ HasSum (fun m => a m * x i ^ m) 0) (k : ∀ m, m < lo ∨ lo + s.card ≤ m → ‖a m‖ * r ^ m ≤ ρ) (m) :
    ‖a m‖ * r ^ m ≤ ρ := by
  induction s using Finset.cons_induction generalizing a x r m with
  | empty => exact k m (by simp; omega)
  | cons i s hi ih =>
    obtain ⟨⟨rfl, z⟩, h⟩ := (Finset.forall_mem_cons _ _).1 h
    have x0 := norm_ne_zero_iff.1 r0
    simp only [← norm_zpow, ← norm_mul, Finset.card_cons] at k ⊢
    choose b hb using fun m => show Summable fun j => if m < j then a j * x i ^ j else 0 from
      (z.summable.indicator (.Ioi m)).congr fun j => by simp [Set.indicator_apply]
    have e (m) : a m * x i ^ m = b (m - 1) - b m := (hasSum_ite_eq m _).unique <| ((hb (m - 1)).sub (hb m)).congr_fun fun j => by grind
    have bd {m} {ε : ℝ} (ε0 : 0 ≤ ε) (k : (∀ j ≤ m, ‖a j * x i ^ j‖ ≤ ε) ∨ ∀ j > m, ‖a j * x i ^ j‖ ≤ ε) : ‖b m‖ ≤ ε := by
      rcases k with k | k
      · rw [← norm_neg, ← zero_sub, ← (z.sub (hb m)).tsum_eq]
        refine norm_tsum_le_of_forall_le fun j => ?_
        split_ifs; exacts [by simpa, by simpa using k j (by omega)]
      · rw [← (hb m).tsum_eq]
        refine norm_tsum_le_of_forall_le fun j => ?_
        split_ifs; exacts [k j ‹_›, by simpa]
    have null : Tendsto b cofinite (𝓝 0) := Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε ε0 => by
      have := Metric.nhds_basis_closedBall.tendsto_right_iff.1 z.summable.tendsto_cofinite_zero ε ε0
      simp only [Int.cofinite_eq, eventually_sup, mem_closedBall_zero_iff] at this ⊢
      exact ⟨(eventually_forall_le_atBot.2 this.1).mono fun _ k => bd ε0.le (.inl k),
        (eventually_forall_ge_atTop.2 this.2).mono fun _ k => bd ε0.le (.inr fun j h => k j h.le)⟩
    replace ih := @ih 1 one_ne_zero b (x · / x i) (fun _ _ e => inj ((div_left_inj' x0).1 e)) fun j hj => by
      have n1 : ‖x j / x i‖ = 1 := by rw [norm_div, (h j hj).1, div_self r0]
      obtain ⟨y, hy⟩ : Summable fun m => b m * (x j / x i) ^ m := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| by
        rw [tendsto_zero_iff_norm_tendsto_zero] at null ⊢
        simpa only [norm_mul, norm_zpow, n1, one_zpow, mul_one] using null
      have := (h j hj).2.unique <| ((((Equiv.subRight 1).hasSum_iff.2 hy).mul_right (x j / x i)).sub hy).congr_fun fun m => by
        simp only [Function.comp, Equiv.subRight_apply]
        rw [mul_assoc, ← zpow_add_one₀ (norm_ne_zero_iff.1 (ne_zero_of_eq_one n1)), sub_add_cancel, ← sub_mul, ← e, div_zpow]; field_simp
      exact ⟨n1, eq_zero_of_mul_eq_self_right (div_ne_one_of_ne (inj.ne (ne_of_mem_of_not_mem hj hi))) (sub_eq_zero.1 this.symm) ▸ hy⟩
    simp only [one_zpow, mul_one] at ih
    replace ih := ih fun m h => bd ρ0 (h.imp (fun _ j _ => k j (by omega)) fun _ j _ => k j (by omega))
    rw [e, sub_eq_add_neg]; exact (norm_add_le_max _ _).trans (by simp [ih])

variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [NormedAlgebra ℚ_[p] C] {E : Edge p G}

theorem conjugates (z : Roots p C) (x : ℚ_[p]) (h : (z.e (.ofAdd x) : C) ≠ 1) : ∃ s : Finset C,
    ‖(z.e (.ofAdd x) : C) - 1‖ ^ s.card = (p : ℝ)⁻¹ ∧ ∀ w ∈ s, ‖w - 1‖ = ‖(z.e (.ofAdd x) : C) - 1‖ ∧ ∃ ζ : Roots p C, ζ.e (.ofAdd x) = w := by
  have pw (i : ℕ) (x : ℚ_[p]) : z.e (.ofAdd x) ^ i = z.e (.ofAdd (i * x)) := by rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖x‖ (show (1 : ℝ) < p from mod_cast hp.out.one_lt)
  have e : (z.e (.ofAdd x) : C) ^ p ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, pw, Units.val_eq_one, z.ker]; simpa using inv_mul_le_one_of_le₀ hn.le (by positivity)
  obtain ⟨_ | k, -, o⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one e)
  · exact (h (orderOf_eq_one_iff.1 o)).elim
  have P := o ▸ IsPrimitiveRoot.orderOf (z.e (.ofAdd x) : C)
  have le {v w : C} (a : IsPrimitiveRoot v (p ^ (k + 1))) (b : IsPrimitiveRoot w (p ^ (k + 1))) : ‖w - 1‖ ≤ ‖v - 1‖ := by
    obtain ⟨i, -, rfl⟩ := a.eq_pow_of_pow_eq_one b.1
    exact Pow.pow_sub_one_le (Pow.lt_of_pow p (show ‖v ^ p ^ (k + 1) - 1‖ < 1 by simp [a.1])).le le_rfl i
  have eq (w) (b : w ∈ primitiveRoots (p ^ (k + 1)) C) := have b := isPrimitiveRoot_of_mem_primitiveRoots b; (le P b).antisymm (le b P)
  refine ⟨_, ?_, fun w b => ⟨eq w b, ?_⟩⟩
  · have := congrArg norm (Polynomial.eval_one_cyclotomic_prime_pow (R := C) (p := p) k)
    rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots P, Pow.norm_p] at this
    rw [← Finset.prod_eq_pow_card eq]; simp [← this, Polynomial.eval_prod, norm_sub_rev]
  obtain ⟨i, -, co, rfl⟩ := P.isPrimitiveRoot_iff.1 (isPrimitiveRoot_of_mem_primitiveRoots b)
  refine ⟨⟨z.e ^ i, fun y => ?_⟩, by simp⟩
  rw [ContinuousMonoidHom.pow_apply, pw, z.ker, norm_mul, Padic.norm_natCast_eq_one_iff.2 co.coprime_mul_left_right.symm, one_mul]

variable [IsAlgClosed C]

end BoundedVanishing
end ArtinSoluble.L
