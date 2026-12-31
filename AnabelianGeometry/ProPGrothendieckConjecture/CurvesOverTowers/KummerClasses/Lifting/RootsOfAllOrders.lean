import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.Lifting.FiniteOrderMatrices
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisAdjoin

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal PadicInt Topology Multiplicative
open scoped Pointwise
variable {p r : ℕ} [Fact p.Prime] [Fact r.Prime] {X X' : ClosedCurveField p} {A : CurveWithCusps X} {A' : CurveWithCusps X'} {t b : X.Ω} {V : X.ValuationRings} {ρ : Qb p} {s g : X.Au} {η : ℕ → Qb p} {e : X.Au → ℤ_[r]}
theorem k1_z (h : A.IsPadicClass r e) (k : ∀ H, A.IsCoveringGroup H → s ∈ H) : e s = 0 := by_contra fun n =>
  (h.2.2 _ (compl_singleton_mem_nhds (Ne.symm n))).elim fun H o => o.2 s (k H o.1) rfl
theorem k1_K (h : A.IsPadicClass r e) : ∀ k ∈ A.K, e k = 0 := fun _ m => k1_z h (Subgroup.mem_sInf.1 m)
theorem k1_Z0 (h : A.IsPadicClass r e) (v : IsPlaceTrivialOnConstants ℚ_[p] V) (n : V ∉ A.C) : A.Z0 V e := fun s j q => k1_z h fun _ o => o.2.2 V v n s j q
theorem class_surjective_of_isUnit_apply (hp : p ≠ 2) (h : A.IsPadicClass r e) (j : s ∈ A.J) (u : IsUnit (e s)) : e.Surjective := by
  obtain ⟨S, -, q, t, m, ht⟩ := A.lv
  let F := IntermediateField.adjoin ℚ_[p] (S ∪ X.ConstantField₃)
  have := isGalois_intermediateField_of_mem ev_holds₂ hp ht (F := F) (IntermediateField.subset_adjoin _ _ (.inl m))
  rw [← Fx_adjoin_eq] at q
  let φ : (X.Ω ≃ₐ[F] X.Ω) →* Multiplicative ℤ_[r] := .mk' (fun a => ofAdd (e (galEquivFixingSubgroup F a))) fun a c => by
    rw [map_mul, Subgroup.coe_mul, h.1 _ (q.ge (galEquivFixingSubgroup F a).2) _ (q.ge (galEquivFixingSubgroup F c).2), ofAdd_add]
  have c : Continuous φ := continuous_of_continuousAt_one φ (by
    rw [ContinuousAt, map_one]
    intro W w
    obtain ⟨H, ⟨-, ⟨T, fT, o⟩, -⟩, k⟩ := h.2.2 W w
    refine mem_map.2 (mem_of_superset ((isOpen_setOf_fixes_of_finite fT).mem_nhds fun _ _ => rfl) fun a y => k (galEquivFixingSubgroup F a).1 (o _ ?_))
    rw [Fx_union_eq_inf]
    exact ⟨mem_Fx_iff_forall_apply_eq.2 y, (l1_cs A).1 (q.ge (galEquivFixingSubgroup F a).2)⟩)
  obtain ⟨u, hu⟩ := u
  intro x
  have : ∀ y : ℤ_[r], ofAdd (y * u) ∈ Set.range φ := fun y => denseRange_natCast.induction_on (p := fun y => ofAdd (y * u.1) ∈ Set.range φ) y
    ((isCompact_range c).isClosed.preimage (continuous_ofAdd.comp (continuous_mul_const _))) fun n => ⟨(galEquivFixingSubgroup F).symm ⟨s, q.le j⟩ ^ n, by
      rw [map_pow, hu, ← nsmul_eq_mul, ofAdd_nsmul]
      exact congrArg (fun a => ofAdd (e a.1) ^ n) ((galEquivFixingSubgroup F).apply_symm_apply _)⟩
  obtain ⟨a, y⟩ := this (x * u⁻¹.1)
  exact ⟨_, (ofAdd.injective y).trans (u.inv_mul_cancel_right x)⟩
def k1_R (τ : ℕ → X.Ω) : Prop := (∀ m ≠ 0, ∀ n, τ (n * m) ^ m = τ n) ∧ τ 0 = 1
theorem conjAction_eq_self_iff {M : Type} [AddCommGroup M] {e : X.Au → M} : cj M g e = e ↔ ∀ s, e (g⁻¹ * s * g) = e s := funext_iff
def k1_C {M : Type} [AddCommGroup M] (e : X.Au → M) : Subgroup X.Au where
  carrier := {g | cj M g e = e}
  one_mem' := conjAction_eq_self_iff.2 (by simp)
  mul_mem' {g h} a c := conjAction_eq_self_iff.2 fun s => by rw [← conjAction_eq_self_iff.1 a s, ← conjAction_eq_self_iff.1 c (g⁻¹ * s * g)]; simp [mul_assoc]
  inv_mem' {g} a := conjAction_eq_self_iff.2 fun s => by rw [← conjAction_eq_self_iff.1 a]; simp [mul_assoc]
theorem curveGroup_le_of_class (h : A.IsPadicClass r e) : A.J ≤ k1_C e := fun g m => conjAction_eq_self_iff.2 fun s => by
  by_cases j : s ∈ A.J
  · have := h.1 _ (inv_mem m) _ m
    rw [inv_mul_cancel, k1_K h 1 (one_mem _)] at this
    rw [h.1 _ (mul_mem (inv_mem m) j) _ m, h.1 _ (inv_mem m) _ j]
    linear_combination -this
  · rw [h.2.1 _ j, h.2.1 _ fun o => j ((mul_mem_cancel_left (inv_mem m)).1 ((mul_mem_cancel_right m).1 o))]
end ProPGrothendieck.CurvesOverTowers
