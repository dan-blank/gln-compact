import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.FormalCocycles
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.InnerElements

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {A : Cu X Q}
def zerosSimpleOrLeastOrder (O : Subgroup Q) (T : Set X.Ω) (G : X.Ω) {m : ℕ} (V : Fin m → A.P) : Prop := (A.Lw O G ∧ (∀ V, A.IsRegularAtPlace O G V) ∧ ∀ V : A.P, X.ev V G = 0 →
  V.1.valuation G = V.1.valuation (A.t - X.c (X.ev V A.t)) ∨ ∀ H ∈ T, V.1.valuation H ≤ V.1.valuation G) ∧ (∀ i j, A.AreConjugatePlaces₂ O (V i) (V j) → i = j) ∧ ∀ W : A.P, X.ev W G = 0 ↔ ∃ i, A.AreConjugatePlaces₂ O (V i) W
variable (hp : p ≠ 2) {O : OpenSubgroup Q} {T : Set X.Ω} {G H : X.Ω} {m : ℕ} {V : Fin m → A.P}
include hp
theorem simple_zeros_off_base_points_of_free_member [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (A : Cu X Q) {O : Subgroup Q} (oO : IsOpen (O : Set Q)) {n : ℕ} {G : Fin n → X.Ω} (li : LinearIndependent (Qb p) G) (i₀ : Fin n) (sp : ∀ f ∈ Submodule.span (Qb p) (Set.range G), A.Lw O f)
    (rg : ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → ∃ H ∈ Submodule.span (Qb p) (Set.range G), A.IsRegularAtPlace O H V) {Y : Set (Qb p)} (hY : Y ∈ cofinite) : ∃ C : Set (Qb p), C.Finite ∧ ∀ a, derivationValuesFree C a →
      (∃ (m : ℕ) (V : Fin m → A.P), zerosSimpleOrLeastOrder O (Submodule.span (Qb p) (Set.range G)) (∑ i, a i • G i) V) ∧ ∀ W : A.P, X.ev W (∑ i, a i • G i) = 0 → ∀ i, X.ev W (G i) ≠ 0 → X.ev W A.t ∈ Y := by
  classical
  obtain ⟨⟨J, hJ, -, mp⟩, -⟩ := co_holds p X hp A.t A.B A.J Q A.π A.mp ⟨O, oO⟩
  replace mp := mp Q id continuousOn_id fun _ _ _ _ => rfl
  replace hJ : ∀ s, s ∈ J ↔ s ∈ A.LayerAutomorphismSet O := hJ
  have ht := mp.rc.1
  have jl := re_le mp.rc mp.ft
  have jg := homomorphismSpace_gm_of_rc mp.rc
  obtain ⟨D, d⟩ := exists_derivation_parameter_eq_one ev_holds₂ hp ht
  choose Sf fS hf using derivation_eval_cofinite hp d
  have E := ((ev_holds₂ p X hp).2 _ ht).2.2
  have gd := (eventually_all.2 fun i => hf (G i)).and ((E _ (li.ne_zero i₀)).and hY)
  obtain ⟨R, -, fR, hR₁⟩ := exists_finite_place_representatives hp ht jl jg ((mem_cofinite.1 gd).union mp.rc.2.1)
  obtain ⟨R', -, fR', hR'⟩ := exists_finite_place_representatives (t := A.t⁻¹) hp (fun a => ht (IsAlgebraic.inv_iff.1 a)) (fun s m => mem_Fx_insert_Cs_iff.2
    ⟨by rw [map_inv₀, (mem_Fx_insert_Cs_iff.1 (jl m)).1], (mem_Fx_insert_Cs_iff.1 (jl m)).2⟩) jg (Set.finite_singleton 0)
  refine ⟨_, ((Set.finite_iUnion fun i => fS (G i)).union
    ((fR.union fR').image2 X.ev (Set.finite_range fun i : _ × _ => G i.1 / G i.2))), fun a fa => ?_⟩
  have lg : ∀ i, A.Lw O (G i) := fun i => sp _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨ω, hω⟩ : ∃ ω, ω = ∑ i, a i • G i := ⟨_, rfl⟩
  have lm : ω ∈ Submodule.span (Qb p) (Set.range G) := hω ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have lw := sp _ lm
  have mv : ∀ {f : X.Ω} {s} {W : X.ValuationRings}, s ∈ J → s f = f → IsPlaceTrivialOnConstants ℚ_[p] (s • W) → f ∈ s • W → X.ev (s • W) f = X.ev W f := fun {f s W} m e v k => by
    have := ev_smul_apply_of_fixes_c (by simpa using Pl_smul_valuationSubring v s⁻¹) (mem_Fx_insert_Cs_iff.1 (jl m)).2 (apply_mem_smul_valuationSubring_iff.1 (e.symm ▸ k : s f ∈ s • W))
    rwa [e] at this
  have mx : ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → (∃ W ∈ R ∪ R', ∃ s ∈ J, s • W = V) → ∀ H ∈ Submodule.span (Qb p) (Set.range G), V.valuation H ≤ V.valuation ω := by
    rintro _ v ⟨W, w, s, m, rfl⟩ H h
    refine hω ▸ valuation_le_free_combination v fa (fun i j k => .inr ⟨W, w, _, ⟨(i, j), rfl⟩, (mv m ?_ v k).symm⟩) H h
    rw [map_div₀, (lg i).1 s ((hJ s).1 m), (lg j).1 s ((hJ s).1 m)]
  have key := fun (W : A.P) (z : ¬ ∀ H ∈ Submodule.span (Qb p) (Set.range G), W.1.valuation H ≤ W.1.valuation ω) => Set.notMem_compl_iff.1 fun b => by
    obtain ⟨U, m, k⟩ := hR₁ W ⟨W.2.1, W.2.2.1, .inl b⟩
    exact z (mx W W.2.1 ⟨U, .inl m, k⟩)
  have der : ∀ H ∈ Submodule.span (Qb p) (Set.range G), ∃ δ : intDerivation (Qb p), ∀ W : A.P, X.ev W ω = 0 →
      (¬ ∀ H ∈ Submodule.span (Qb p) (Set.range G), W.1.valuation H ≤ W.1.valuation ω) → X.ev W H + X.ev W (D ω) * δ (X.ev W A.t) = 0 := fun H h => by
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h
    obtain ⟨δ, d1, d2⟩ := fa b
    refine ⟨δ, fun W z y => ?_⟩
    have k1 := (key W y).1
    have w : W.1 ∈ X.PP A.t {X.ev W A.t} := ⟨W.2.1, W.2.2.1, rfl⟩
    have m := fun i => (lg i).2.1 W
    have e := fun i => (k1 i W w).2 (m i) δ fun c m => d1 c (.inl (Set.mem_iUnion.2 ⟨i, m⟩))
    have := congrArg δ ((sum_smul_mem_and_eval_sum w.1 a m).2.symm.trans (hω ▸ z))
    simp only [hω, map_sum, Derivation.map_smul, (sum_smul_mem_and_eval_sum w.1 b m).2, (sum_smul_mem_and_eval_sum w.1 a fun i => (k1 i W w).1).2, Finset.sum_mul, ← Finset.sum_add_distrib]
    simp only [map_sum, Derivation.leibniz, e, d2, map_zero, smul_eq_mul] at this
    exact (Finset.sum_congr rfl fun i _ => by ring).trans this
  have nd : ∀ W : A.P, X.ev W ω = 0 → (¬ ∀ H ∈ Submodule.span (Qb p) (Set.range G), W.1.valuation H ≤ W.1.valuation ω) → X.ev W (D ω) ≠ 0 := fun W z y o => by
    obtain ⟨δ, k⟩ := der _ (Submodule.subset_span ⟨i₀, rfl⟩)
    simpa [((valuation_eq_one_iff_mem_and_ev_ne_zero W.2.1).1 ((key W y).2.1 W ⟨W.2.1, W.2.2.1, rfl⟩)).2, o] using k W z y
  have o : ω ≠ 0 := fun o => by
    obtain ⟨δ, -, d2⟩ := fa 1
    simpa [Fintype.linearIndependent_iff.1 li a (hω ▸ o) i₀] using d2 i₀
  have fz : {z | ∃ W : A.P, X.ev W ω = 0 ∧ X.ev W A.t = z}.Finite := (mem_cofinite.1 (E ω o)).subset fun _ ⟨W, z, e⟩ h => ((valuation_eq_one_iff_mem_and_ev_ne_zero W.2.1).1 (h W ⟨W.2.1, W.2.2.1, e⟩)).2 z
  obtain ⟨R₀, s0, f0, h0⟩ := exists_finite_place_representatives hp ht jl jg fz
  obtain ⟨m, V, hV, inj⟩ := exists_fin_representatives_of_equivalence (fun W : A.P => X.ev W ω = 0) (r := A.AreConjugatePlaces₂ O) ⟨fun _ => ⟨1, (hJ _).1 J.one_mem, one_smul _ _⟩,
    fun ⟨s, m, e⟩ => ⟨s⁻¹, (hJ _).1 (inv_mem ((hJ _).2 m)), inv_smul_eq_iff.2 e.symm⟩,
    fun ⟨s, m, e⟩ ⟨s', m', e'⟩ => ⟨s' * s, (hJ _).1 (mul_mem ((hJ _).2 m') ((hJ _).2 m)), by rw [mul_smul, e, e']⟩⟩
    (f0.preimage Subtype.val_injective.injOn) (fun W z => by
      obtain ⟨U, m, s, k, e⟩ := h0 W ⟨W.2.1, W.2.2.1, W, z, rfl⟩
      exact ⟨⟨U, PP_mono (by rintro _ ⟨W, _, rfl⟩; exact W.2.2.2) (s0 m)⟩, m, s, (hJ _).1 k, e⟩) fun U W ⟨s, k, e⟩ z => by
      rw [← e, mv ((hJ _).2 k) (lw.1 s k) (e ▸ W.2.1) (e ▸ lw.2.1 W), z]
  rw [← hω]
  refine ⟨⟨m, V, ⟨lw, fun W w w' pm => ?_, fun W z => or_iff_not_imp_right.2 fun y => ?_⟩, inj, hV⟩, fun W z i e => (key W fun y => (((valuation_eq_one_iff_mem_and_ev_ne_zero W.2.1).2 ⟨(lg i).2.1 W, e⟩).ge.trans
    (y _ (Submodule.subset_span ⟨i, rfl⟩))).not_gt ((ev_eq_zero_iff_valuation_lt_one W.2.1 (lw.2.1 W)).1 z)).2.2⟩
  · have v : IsPlaceTrivialOnConstants ℚ_[p] W := pm.elim (·.1.1) (·.1)
    obtain ⟨H, h, o⟩ := rg W v
    have l := mul_le_mul_right (mx W v (pm.elim (fun q => (hR₁ W (PP_mono Set.subset_union_right q.1)).imp fun _ k => ⟨.inl k.1, k.2⟩)
      fun q => (hR' W ⟨v, inv_mem_and_ev_inv_eq_zero_of_notMem v q.2.1⟩).imp fun _ k => ⟨.inr k.1, k.2⟩) H h) (W.valuation w')
    rw [← map_mul, ← map_mul] at l
    have q := lw.2.2 W w w' pm
    refine (o w w' pm).imp (fun o z => (((valuation_eq_one_iff_mem_and_ev_ne_zero v).2 ⟨((sp _ h).2.2 W w w' pm).1, o⟩).ge.trans l).not_gt ((ev_eq_zero_iff_valuation_lt_one v q.1).1 z))
      fun o => ⟨o.1, fun s k => ?_, q.2.resolve_left o.1, fun y a b => (o.2.2.2 y a b).trans l⟩
    obtain ⟨a1, a2⟩ := mem_Fx_insert_Cs_iff.1 (jl ((hJ _).2 k))
    rw [map_mul, lw.1 s k]
    rcases pm with ⟨-, rfl, rfl⟩ | ⟨-, -, -, rfl⟩ <;> simp [a1, a2]
  · have o := taylorPoly_ord hp mp.rc mp.ft W.2 D d 2 (fun s k => lw.1 s ((hJ _).1 k)) (lw.2.1 W)
    have q : W.1.valuation (X.c (X.ev W (D ω)) * (A.t - X.c (X.ev W A.t))) = W.1.valuation (A.t - X.c (X.ev W A.t)) := by
      rw [map_mul, valuation_c_eq_one W.2.1 (nd W z y), one_mul]
    refine (Valuation.map_eq_of_sub_lt _ (q ▸ lt_of_le_of_lt (by simpa [derivationTaylorPolynomial, Finset.sum_range_succ, z] using o) ?_)).trans q
    exact pow_lt_self_of_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (sub_const_ne_zero_of_transcendental₂ ht _))) (valuation_sub_placeValue_lt_one W.2.1 W.2.2.1) one_lt_two
end ProPGrothendieck.HyperbolicCurves
