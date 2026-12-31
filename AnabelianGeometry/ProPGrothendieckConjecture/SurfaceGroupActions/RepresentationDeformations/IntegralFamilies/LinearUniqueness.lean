import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.IntegralSeries

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.M
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {V σ : Type} [Group V] [TopologicalSpace V]
omit [TopologicalSpace V] in
theorem isLinearMap_iteratedDifference (l : List V) : IsLinearMap ℂ_[p] (IteratedDifference₂ l : (V → ℂ_[p]) → _) := by
  induction l with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | cons a l h => exact ⟨fun _ _ => funext fun y => by simp only [IteratedDifference₂, h.1, Pi.add_apply]; ring, fun _ _ => funext fun y => by simp [IteratedDifference₂, h.2, mul_sub]⟩
omit [TopologicalSpace V] in
theorem iteratedDifference_left_and_right_difference (l : List V) (x y) (f : V → ℂ_[p]) : IteratedDifference₂ (l ++ [x]) f = IteratedDifference₂ l (fun v => f (x * v) - f v) ∧ IteratedDifference₂ l (fun v => f (v * y) - f v) = fun v => IteratedDifference₂ l f (v * y) - IteratedDifference₂ l f v := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a l h => exact ⟨funext fun v => by simp only [List.cons_append, IteratedDifference₂, h], funext fun v => by simp only [IteratedDifference₂, h, mul_assoc]; ring⟩
omit [TopologicalSpace V] in
theorem dl_cocycle_eq_coeff_add_prod_mul (ch : V →* PS p σ) (h : ∀ v, ch v 0 = 1) {c k : V → PS p σ} (e : ∀ x y, c (x * y) = k x + ch x * c y) (o : ∀ v, k v 0 = 0) (l : List V) :
    l.length ≤ (l.map (ch · - 1)).prod.order ∧ ∃ A : PS p σ, l.length ≤ A.order ∧ (k = 0 → A = 0) ∧ ∀ I y, IteratedDifference₂ l (c · I) y = coeff I (A + (l.map (ch · - 1)).prod * c y) := by
  induction l with
  | nil => exact ⟨by simp, 0, by simp, fun _ => rfl, fun I y => by simp; rfl⟩
  | cons a l i =>
    obtain ⟨u, A, -, -, w⟩ := i
    have t : ∀ B : PS p σ, constantCoeff B = 0 → ((a :: l).length : ℕ∞) ≤ (B * (l.map (ch · - 1)).prod).order := fun B b => le_trans (by
      rw [List.length_cons, Nat.cast_succ, add_comm]; exact add_le_add (one_le_order_iff_constCoeff_eq_zero.2 b) u) le_order_mul
    refine ⟨t _ (by rw [map_sub, map_one]; exact sub_eq_zero.2 (h a)), _, t _ (o a), fun z => by simp [z], fun I y => ?_⟩
    simp only [IteratedDifference₂, w, e, ← map_sub, List.map_cons, List.prod_cons]
    congr 1; ring
theorem iteratedDifference_perm_of_isPolynomialInHoms {f : V → ℂ_[p]} (h : IsPolynomialInHoms f) {l l' : List V} (e : l.Perm l') : IteratedDifference₂ l f = IteratedDifference₂ l' f := by
  have k : ∀ (l : List V) x a b y, IteratedDifference₂ l f (x * (a * (b * y))) = IteratedDifference₂ l f (x * (b * (a * y))) := fun l => by
    induction l with
    | nil =>
      intro x a b y
      show f _ = f _
      induction h using Algebra.adjoin_induction with
      | mem φ m => simp only [m.2]; ring
      | algebraMap => rfl
      | add _ _ _ _ u v => exact congrArg₂ (· + ·) u v
      | mul _ _ _ _ u v => exact congrArg₂ (· * ·) u v
    | cons c l i => intro x a b y; simp only [IteratedDifference₂, ← mul_assoc c x, i _ a]
  induction e with
  | nil => rfl
  | cons _ _ i => simp only [IteratedDifference₂, i]
  | swap a b l => exact funext fun y => by have := k l 1 a b y; simp only [IteratedDifference₂, one_mul] at *; rw [this]; ring
  | trans _ _ u v => exact u.trans v
theorem prod_map_X_eq_monomial_toFinsupp (w : List σ) [DecidableEq σ] : (w.map X).prod = monomial (Multiset.toFinsupp (w : Multiset σ)) (1 : ℂ_[p]) := by
  induction w with
  | nil => simp
  | cons a w i => rw [List.map_cons, List.prod_cons, i, X_def, monomial_mul_monomial, ← Multiset.cons_coe, ← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton, one_mul]
end ProPGrothendieck.SurfaceGroupOuterActions.M
