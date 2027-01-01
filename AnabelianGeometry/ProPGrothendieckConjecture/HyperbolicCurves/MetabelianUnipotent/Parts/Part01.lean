import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.FormalCocycles
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Forms.NonHyperelliptic
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.CommutatorTraces
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.BigOrKernelPreserving
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.RankOfFamily
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Punctures.WeightZeroKernel

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter AbsoluteGrothendieck ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y Y₀ : ClosedProPSurfaceGroup p} {A : Cu X Y.Q} {A₀ : Cu X Y₀.Q} {n : ℕ} {l : Fin n → Y.Q → ℂ_[p]} {g : Fin n → X.Ω}
theorem six_le_card_forms_and_basePointFree {h : ℕ} {x : Ix h → Y.Q} (sx : Y.IsSurfaceSystemOf ⊤ x) (tg : A.IsProPGroupOfCurve₂) (nc : ∀ V, ¬ A.IsCuspPlace V) (h6 : 6 ≤ h) (sp : ∀ f, A.Lw ⊤ f ↔ f ∈ Submodule.span (Qb p) (Set.range g)) :
    6 ≤ n ∧ (∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → ∃ H ∈ Submodule.span (Qb p) (Set.range g), A.IsRegularAtPlace ⊤ H V) ∧ ∀ V : A.P, (fun i => X.ev V (g i)) ≠ 0 := by
  have hp := Y.odd
  obtain ⟨L, hL, _, _, _, rfl⟩ := sx.2.elim fun _ k => exists_layer_field_genus_of_isProPSurfaceGroup tg nc sx.1 k.2
  have tL : A.t ∈ L := hL.ge fun s hs => mem_Fx_singleton_iff.1 (A.mp.ft hs.1)
  have := SurfaceActionWeightCriterion.isAlgebraic_of_gn (L := L) ⟨_, ‹_›, ‹_›, rfl⟩
  obtain ⟨d0, lw⟩ := dx_ne_zero_and_lw_iff_mem_ws hp nc hL tL
  have k : ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → ∃ H, A.Lw ⊤ H ∧ (V ∈ X.PP A.t A.Bᶜ → X.ev V H ≠ 0) ∧ (V ∉ X.PP A.t A.Bᶜ → A.IsRegularAtPlace ⊤ H V) := fun V v => by
    obtain ⟨P, a⟩ := (pl_iff_exists_place_comap_eq₂ (L := L) V).1 v
    obtain ⟨ω, o, b, c⟩ := exists_regular_differential_ord_eq_zero (by omega) P
    have l := (lw (ω / _)).2 (by rw [div_mul_cancel₀ _ d0]; exact (mem_formSubspaceOfDivisor_iff _ _).2 (.inr b))
    have q := And.intro (div_ne_zero o d0) ((congrArg _ (div_mul_cancel₀ ω d0)).trans c)
    exact ⟨_, l, fun w => (eval_ne_zero_iff_ord_mul_differential_eq_zero hp nc hL tL a l w).2 q, fun w => (rg_iff_ordw_eq_zero hp nc hL tL a l v w).2 q⟩
  refine ⟨?_, fun V v => (k V v).imp fun H q => ⟨(sp _).1 q.1, fun w w' m => q.2.2 (exists_pm_iff_pl_and_notMem_PP.1 ⟨w, w', m⟩).2 w w' m⟩, fun V o => ?_⟩
  · have r := riemann_roch₂ (0 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) L)
    rw [dm_WW_eq_finrank_WS, dim_riemannRoch_zero] at r
    have : FiniteDimensional (Qb p) (Submodule.span (Qb p) (Set.range g)) := .span_of_finite _ (Set.finite_range _)
    have a := LinearMap.finrank_le_finrank_of_injective (f := (L.val.toLinearMap ∘ₗ LinearMap.mulRight (Qb p) (dx (Qb p) L ⟨A.t, tL⟩)⁻¹).restrict (p := FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (0 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) L))
      (q := Submodule.span (Qb p) (Set.range g)) fun ω m => (sp _).1 ((lw (ω * _⁻¹)).2 (by rwa [inv_mul_cancel_right₀ d0])))
      fun a b e => Subtype.ext (mul_right_cancel₀ (inv_ne_zero d0) (Subtype.ext (congrArg Subtype.val e :)))
    have b := finrank_range_le_card (R := Qb p) g
    simp [deg] at r
    rw [Set.finrank, Fintype.card_fin] at b
    omega
  · obtain ⟨H, a, b, -⟩ := k V V.2.1
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((sp _).1 a)
    exact b V.2 (by simp [(eval_sum_smul_of_mem V.2.1 c fun i => ((sp _).2 (Submodule.subset_span ⟨i, rfl⟩)).2.1 V).2, fun i => show X.ev V (g i) = 0 from congrFun o i])
variable (A₀ A) in
def isWeightPreservingLinear (v : (Y.Q → ℂ_[p]) → Y₀.Q → ℂ_[p]) : Prop := (∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → ∀ (a : ℂ_[p]) m, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m → v (a • l + m) = a • v l + v m) ∧ ∀ k l, A.HasWeight₂ ⊤ k l → A₀.HasWeight₂ ⊤ k (v l)
variable {v : (Y.Q → ℂ_[p]) → Y₀.Q → ℂ_[p]}
theorem map_sum_smul_of_isWeightPreservingLinear (h : isWeightPreservingLinear A A₀ v) {I : Type} (T : Finset I) {l : I → Y.Q → ℂ_[p]} (z : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (l i)) (b : I → ℂ_[p]) : v (∑ i ∈ T, b i • l i) = ∑ i ∈ T, b i • v (l i) := by
  induction T using Finset.cons_induction with
  | empty => simpa using h.1 0 (d1_zero _) 1 0 (d1_zero _)
  | cons i T _ o => rw [Finset.sum_cons, Finset.sum_cons, h.1 _ (z i) _ _ (cocycle_finset_sum_and_form_sum (A := A) Y.odd co_holds ⊤ T z b).1, o]
theorem near_exists_galois_action_top (tg : A.IsProPGroupOfCurve₂) : HoldsNearIdentity₃ X fun s => ∃ κ, A.IsCompatibleAutomorphismPair s κ ∧ ∀ u, u⁻¹ * κ u ∈ (⊤ : Subgroup Y.Q) := ((galoisActionAndLayers_holds p X Y.odd _ A tg).2.2.1 ⊤).1
theorem wv_sum_and_bz_sum_eq_ev_sum (h : ∀ i, A.HasWeight₂ ⊤ 1 (l i) ∧ A.Lw ⊤ (g i) ∧ ∀ V, A.bz 1 (l i) V = X.ev V (g i)) (a : Fin n → Qb p) :
    A.HasWeight₂ ⊤ 1 (∑ i, (a i : ℂ_[p]) • l i) ∧ ∀ V, A.bz 1 (∑ i, (a i : ℂ_[p]) • l i) V = X.ev V (∑ i, a i • g i) := by
  obtain ⟨z, b⟩ := cocycle_finset_sum_and_form_sum (A := A) Y.odd co_holds ⊤ .univ (fun i => (h i).1.1) fun i => (a i : ℂ_[p])
  refine ⟨⟨z, nearOne_mono (nearOne_and (nearOne_forall fun i => (h i).1.2) (nearOne_forall fun i => nearOne_res_smul_eq (a i))) fun s o κ k u m => ?_⟩, fun V => ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [galois_smul_sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [o.1 i κ k u m, o.2 i]; ring
  · rw [b, (eval_sum_smul_of_mem V.2.1 a fun i => (h i).2.1.2.1 V).2]
    simp [(h _).2.2, PadicComplex.coe_eq, Algebra.smul_def]
variable (A) in
theorem exists_coeffs_formValue_weightPreserving (tg : A.IsProPGroupOfCurve₂) : ∃ (n : ℕ) (l : Fin n → Y.Q → ℂ_[p]) (g : Fin n → X.Ω), LinearIndependent (Qb p) g ∧ (∀ f, A.Lw ⊤ f ↔ f ∈ Submodule.span (Qb p) (Set.range g)) ∧
    (∀ i, A.HasWeight₂ ⊤ 1 (l i) ∧ A.Lw ⊤ (g i) ∧ ∀ V, A.bz 1 (l i) V = X.ev V (g i)) ∧ (∀ c, A.HasWeight₂ ⊤ 1 c → ∃ b : Fin n → Qb p, c = ∑ i, (b i : ℂ_[p]) • l i) ∧
    ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c → ∃ b : Fin n → ℂ_[p], ∀ (Y₀ : ClosedProPSurfaceGroup p) (A₀ : Cu X Y₀.Q) v, A₀.IsProPGroupOfCurve₂ → isWeightPreservingLinear A A₀ v → ∀ V, A₀.bz 1 (v c) V = ∑ i, b i * A₀.bz 1 (v (l i)) V := by
  obtain ⟨m, n, e, l, g, li, sp, he, hl, un⟩ := weightsZeroAndOne_holds p X Y.odd _ A tg ⟨⊤, Subgroup.normal_top⟩
  refine ⟨n, l, g, li, sp, fun i => ⟨(hl i).1, (sp _).2 (Submodule.subset_span ⟨i, rfl⟩), (hl i).2⟩, fun c w => (exists_eq_sum_of_wv Y.odd (near_exists_galois_action_top tg) (fun i => (he i).1) (fun i => (hl i).1) un w).imp
    fun b k => funext fun u => by simpa using k u, fun c z => ?_⟩
  obtain ⟨⟨a, b⟩, k, -⟩ := un c z
  refine ⟨b, fun Y₀ A₀ v t0 M V => ?_⟩
  rw [show c = ∑ i, Sum.elim a b i • Sum.elim e l i from funext fun u => by simpa using k u trivial, map_sum_smul_of_isWeightPreservingLinear M _ (fun i => i.rec (fun i => (he i).1.1) fun i => (hl i).1.1),
    (cocycle_finset_sum_and_form_sum (A := A₀) Y.odd co_holds ⊤ .univ (l := fun i => v (Sum.elim e l i)) (fun i => i.rec (fun i => (M.2 _ _ (he i).1).1) fun i => (M.2 _ _ (hl i).1).1) _).2]
  simp [fun i => bz_eq_zero_of_weight_zero t0 ⊤ (M.2 _ _ (he i).1)]
end ProPGrothendieck.HyperbolicCurves
