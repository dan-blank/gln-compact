import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.FunctionCoefficients

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter B
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {O : Subgroup X.Q} {σ n : Type}
theorem iteratedDifference_concat_eq_sub {Q A : Type} [Monoid Q] [CommRing A] (l : List Q) (x : Q) (f : Q → A) : IteratedDifference₂ (l ++ [x]) f = IteratedDifference₂ l ((fun y => f (x * y)) - f) := by
  induction l with
  | nil => rfl
  | cons z l i => simp only [List.cons_append, IteratedDifference₂, i]
theorem kf_df {c} {f : X.F} (h : IsKilledByAugmentationPower O (c + 1) f) {x} (m : x ∈ O) : IsKilledByAugmentationPower O c ((fun y => f (x * y)) - f) :=
  ⟨(h.1.comp (continuous_const_mul x)).sub h.1, fun l u v => iteratedDifference_concat_eq_sub l x f ▸ h.2 _ (by simp [u]) fun z w => (List.mem_append.1 w).elim (v z) fun e => List.mem_singleton.1 e ▸ m⟩
variable (O) in
def kfS : Submodule ℂ_[p] X.F where
  carrier := {f | ∃ c, IsKilledByAugmentationPower O c f}
  zero_mem' := ⟨0, (evP O 0).zero_mem⟩
  add_mem' := fun ⟨c, a⟩ ⟨d, b⟩ => ⟨c + d, (evP O _).add_mem (polynomialOnSubgroup_mono a le_rfl (by omega)) (polynomialOnSubgroup_mono b le_rfl (by omega))⟩
  smul_mem' r _ := fun ⟨c, a⟩ => ⟨c, (evP O c).smul_mem r a⟩
theorem kf_cm {κ : Type} [Finite κ] {u : κ → X.F} (h : ∀ k, u k ∈ kfS O) : ∀ᶠ c in atTop, ∀ k, IsKilledByAugmentationPower O c (u k) :=
  eventually_all.2 fun k => let ⟨c, a⟩ := h k; (eventually_ge_atTop c).mono fun _ b => polynomialOnSubgroup_mono a le_rfl b
open Classical in
theorem kf_co {κ : Type} [Fintype κ] (u v : κ → PS p σ) (I) : (∑ k, u k * v k) I = ∑ j : κ × Finset.HasAntidiagonal.antidiagonal I, u j.1 j.2.1.1 * v j.1 j.2.1.2 := by
  show MvPowerSeries.coeff I (∑ k, u k * v k) = _
  rw [map_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun k _ => by rw [MvPowerSeries.coeff_mul, ← Finset.sum_coe_sort]; rfl
variable [Fintype n] [DecidableEq n]
section
variable {A : Type} [CommRing A]
def dualNumberMatrix₂ (a b : Matrix n n A) : Matrix n n (DualNumber A) := .of fun k l => ⟨a k l, b k l⟩
omit [DecidableEq n] [Fintype n] in
theorem dualNumberMatrix_fst_snd (a b : Matrix n n A) (k l) : (dualNumberMatrix₂ a b k l).fst = a k l ∧ (dualNumberMatrix₂ a b k l).snd = b k l := ⟨rfl, rfl⟩
omit [DecidableEq n] in
theorem dualNumberMatrix_mul (a b c d : Matrix n n A) : dualNumberMatrix₂ a b * dualNumberMatrix₂ c d = dualNumberMatrix₂ (a * c) (a * d + b * c) := by
  ext k l <;> simp [dualNumberMatrix_fst_snd, mul_apply, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum, Finset.sum_add_distrib]
omit [DecidableEq n] [Fintype n] in
theorem dualNumberMatrix_add (a b c d : Matrix n n A) : dualNumberMatrix₂ a b + dualNumberMatrix₂ c d = dualNumberMatrix₂ (a + c) (b + d) := rfl
omit [DecidableEq n] in
theorem snd_trace_dualNumberMatrix (a b : Matrix n n A) : (dualNumberMatrix₂ a b).trace.snd = b.trace := by simp [dualNumberMatrix_fst_snd, trace, TrivSqZeroExt.snd_sum]
omit [Fintype n] in
theorem dualNumberMatrix_one_zero : dualNumberMatrix₂ (1 : Matrix n n A) 0 = 1 := by ext k l <;> by_cases h : k = l <;> simp [dualNumberMatrix_fst_snd, one_apply, h]
end
theorem kf_in {ρ : X.Q →* Matrix n n (PS p σ)} (f : IsIntegralResiduallyTrivial ρ) (Z) : (De ρ fun q => Z * ρ q - ρ q * Z) ∧ IsInnerUpToScalar ρ fun q => Z * ρ q - ρ q * Z := by
  refine ⟨⟨fun k l I => ?_, fun x y => by simp only [map_mul]; noncomm_ring⟩, 1, Z, one_ne_zero, fun _ => one_smul _ _⟩
  classical
  refine .congr ?_ fun q => (congrArg₂ (· - ·) (kf_co _ _ I) (kf_co _ _ I)).symm
  exact (continuous_finsetSum _ fun _ _ => (f _ _ _).1.const_mul _).sub (continuous_finsetSum _ fun _ _ => (f _ _ _).1.mul_const _)
end ProPGrothendieck.SurfaceGroupOuterActions
