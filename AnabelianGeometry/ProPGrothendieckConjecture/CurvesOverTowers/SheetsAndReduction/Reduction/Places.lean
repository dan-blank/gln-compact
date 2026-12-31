import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.Reduction.ReducedDivisors

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves Metric Polynomial
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A U : CurveWithCusps X} {v : SheetVertexData X} {N : ℕ} {χ : X.Au → ZMod N} {r : Qb p → PrimeFieldAlgClosure p} {a b : Qb p} {W : X.ValuationRings} {s : X.Au} {w : X.Ω} {x : QuadraticArtinSchreierPoint p}
theorem classMap_reduction_aux {τ} (mv : InducesDivisorClassMap (p := p) (fun x => (x.1, x.2 + 1)) τ) (k : ℕ) (x : QuadraticArtinSchreierPoint p) : (τ ^ k) (Finsupp.single x 1 : QuadraticArtinSchreierPoint p →₀ ℤ) = (Finsupp.single (a3_p 1 (by simp) k x) 1 : QuadraticArtinSchreierPoint p →₀ ℤ) := by
  induction k with
  | zero => exact congrArg (fun y => ((Finsupp.single y 1 : QuadraticArtinSchreierPoint p →₀ ℤ) : DivisorClassGroup₂ p)) (Subtype.ext (by simp [a3_p]))
  | succ k ih => rw [pow_succ', Module.End.mul_apply, ih]; exact mv _ _ (by simp [a3_p, add_assoc])
abbrev sheetPlaceOrbits (U : CurveWithCusps X) (v : SheetVertexData X) := Quotient ((MulAction.orbitRel U.J X.ValuationRings).comap (Subtype.val : v.P → _))
theorem s4_q {a b : v.P} : (⟦a⟧ : sheetPlaceOrbits U v) = ⟦b⟧ ↔ ∃ s ∈ U.J, s • b.1 = a.1 := Quotient.eq.trans ⟨fun ⟨s, e⟩ => ⟨s, s.2, e⟩, fun ⟨s, j, e⟩ => ⟨⟨s, j⟩, e⟩⟩
def IsSheetOrderFunction (U : CurveWithCusps X) (v : SheetVertexData X) (w : X.Ω) (o : sheetPlaceOrbits U v →₀ ℤ) : Prop := ∀ W : v.P, W.1.valuation w = W.1.valuation (v.t - X.c (X.ev W.1 v.t)) ^ o ⟦W⟧
variable {H : Subgroup X.Au} (h : VertexSubgroupData A U v χ r H)
include h
namespace VertexSubgroupData
theorem v0 (W : X.ValuationRings) (a : Qb p) : W.valuation (v.t - X.c a) ≠ 0 := by simpa using sub_const_ne_zero_of_transcendental₂ h.vx.1 _
theorem oe {n : ℤ} {a} : W.valuation w = W.valuation (v.t - X.c a) ^ n ↔ W.valuation (w / (v.t - X.c a) ^ n) = 1 := by rw [map_div₀, map_zpow₀, div_eq_one_iff_eq (zpow_ne_zero _ (h.v0 W a))]
theorem valuation_eq_pow_smul_place (ei : ∀ s ∈ U.J, ∃ a ≠ 0, s w = X.c a * w) (k : W ∈ v.P) (j : s ∈ U.J) {n : ℤ} (e : W.valuation w = W.valuation (v.t - X.c (X.ev W v.t)) ^ n) : (s • W).valuation w = (s • W).valuation (v.t - X.c (X.ev (s • W) v.t)) ^ n := by
  obtain ⟨a, a0, q⟩ := ei s j
  have := (valuation_smul_eq_one_iff (s := s)).2 (h.oe.1 e)
  rw [map_div₀ s, map_zpow₀, map_sub, q, (mem_Fx_insert_Cs_iff.1 (h.lh (h.uh j))).1, (mem_Fx_insert_Cs_iff.1 (h.lh (h.uh j))).2, mul_div_assoc, map_mul, valuation_c_eq_one (Pl_smul_valuationSubring k.1.1 s) a0, one_mul] at this
  rw [(h.mv (h.uh j) k).2]; exact h.oe.2 this
theorem rq : ∃ π : sheetPlaceOrbits U v → QuadraticArtinSchreierPoint p, ∀ W : v.P, v.R r W (π ⟦W⟧) := by
  choose π e using fun c : sheetPlaceOrbits U v => (h.yn c.out.2).2.2
  refine ⟨π, fun W => ⟨W.2, ?_⟩⟩
  obtain ⟨s, j, q⟩ := s4_q.1 (Quotient.out_eq (⟦W⟧ : sheetPlaceOrbits U v))
  rw [(e _).2, ← q, SheetVertexData.S, SheetVertexData.S, (h.mv (h.uh j) W.2).2, ← ev_smul_apply_of_fixes_c W.2.1.1 (mem_Fx_insert_Cs_iff.1 (h.lh (h.uh j))).2 (h.vx.2.2.2.1 _ W.2).2.1, h.yj j]
theorem dv {π : sheetPlaceOrbits U v → QuadraticArtinSchreierPoint p} (hπ : ∀ W : v.P, v.R r W (π ⟦W⟧)) (ei : ∀ s ∈ U.J, ∃ a ≠ 0, s w = X.c a * w) {E} : IsDivisorReduction₃ U v r w E ↔ ∃ o, IsSheetOrderFunction U v w o ∧ E = o.mapDomain π := by
  classical
  constructor
  · rintro ⟨k, W, n, x, rfl, a, c⟩
    refine ⟨∑ i, Finsupp.single ⟦⟨W i, (a i).1⟩⟧ (n i), fun Y => ?_, by
      rw [Finsupp.mapDomain_finsetSum]; exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.mapDomain_single, ← show x i = π _ from Subtype.ext ((a i).2.1.trans (hπ ⟨_, (a i).1⟩).2.symm)]⟩
    rw [Finsupp.finsetSum_apply]
    by_cases q : ∃ i, ∃ s ∈ U.J, s • W i = Y
    · obtain ⟨i, s, j, e⟩ := q
      rw [(s4_q (b := ⟨W i, (a i).1⟩)).2 ⟨s, j, e⟩, Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun i' _ ne => Finsupp.single_eq_of_ne fun z => (s4_q.1 z).elim fun g u => ne ((a i').2.2.2 i g u.1 u.2), Finsupp.single_eq_same, ← e]
      exact h.valuation_eq_pow_smul_place ei (a i).1 j (a i).2.2.1
    · rw [Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne fun z => q ⟨i, s4_q.1 z⟩, zpow_zero, (c Y Y.2).resolve_right q]
  · rintro ⟨o, a, rfl⟩
    let e := o.support.equivFin.symm
    refine ⟨_, fun i => (e i).1.out, fun i => o (e i), fun i => π (e i), (Finset.sum_coe_sort _ _).symm.trans (e.sum_comp _).symm, fun i => ⟨Subtype.prop _, by simpa using (hπ (e i).1.out).2, by simpa using a (e i).1.out,
      fun j s g q => e.injective (Subtype.ext (by simpa using (s4_q.2 ⟨s, g, q⟩).symm))⟩, fun Y y => (em (o (⟦⟨Y, y⟩⟧) = 0)).imp (fun z => by simpa [z] using a ⟨Y, y⟩) fun z => ⟨e.symm ⟨_, Finsupp.mem_support_iff.2 z⟩, (s4_q (a := ⟨Y, y⟩)).1 (by simp)⟩⟩
theorem exists_isSheetOrderFunction_of_fixed (w0 : w ≠ 0) (ei : ∀ s ∈ U.J, ∃ a ≠ 0, s w = X.c a * w) {K} (o : U.IsCoveringGroup K) (fx : ∀ s ∈ K, s w = w) : ∃ o, IsSheetOrderFunction U v w o := by
  choose n e using fun c : sheetPlaceOrbits U v => exists_valuation_eq_valuation_sub_zpow h.hp h.vx.1 (o.1.trans (h.uh.trans h.lh)) o.2.1 c.out.2.1 (fun s g q => o.2.2 _ c.out.2.1.1 (h.le.2 ▸ (h.vx.2.2.2.1 _ c.out.2).1) s (h.un c.out.2 s g q) q) fx w0
  obtain ⟨F, l, f, c⟩ := exists_finite_orbit_representatives_places h.hp h.vx.1 (show Set.Finite _ from ((ev_holds₂ p X h.hp).2 _ h.vx.1).2.2 w w0) (A := {W ∈ v.P | W.valuation w ≠ 1}) (fun W k => ⟨k.1.1.1, k.1.1.2.1, fun q => k.2 (q W ⟨k.1.1.1, k.1.1.2.1, rfl⟩)⟩) v.y v.y
  refine ⟨.ofSupportFinite n (((f.preimage Subtype.val_injective.injOn).image (Quotient.mk _)).subset fun z m => ?_), fun W => ?_⟩
  · obtain ⟨Y, y, s, g, q, d, -⟩ := c z.out ⟨z.out.2, fun u => m ((zpow_eq_one_iff_right₀ zero_le (valuation_sub_placeValue_lt_one z.out.2.1.1 z.out.2.1.2.1).ne).1 ((e z).symm.trans u))⟩
    refine ⟨⟨Y, (l y).1⟩, y, (s4_q.2 ⟨s, by_contra fun u => ?_, q⟩).symm.trans z.out_eq⟩
    obtain ⟨i, i0, t⟩ := h.tr (h.sh.2.2.2.2 s g Y (l y).1 (q ▸ z.out.2)) u
    have := t Y (l y).1
    rw [← ev_smul_apply_of_fixes_c (l y).1.1.1 (mem_Fx_insert_Cs_iff.1 g).2 (h.vx.2.2.2.1 _ (l y).1).2.1, d] at this
    exact i0 (left_eq_add.1 this)
  · obtain ⟨s, j, q⟩ := s4_q.1 (Quotient.out_eq (⟦W⟧ : sheetPlaceOrbits U v)).symm
    rw [← q]; exact h.valuation_eq_pow_smul_place ei (Subtype.prop _) j (e _)
theorem nu {g} (i : IsInertiaFixingCharacter A χ g) : g⁻¹ * s * g ∈ U.J ↔ s ∈ U.J := by rw [h.ke, h.ke, show χ (g⁻¹ * s * g) = χ s from congrFun i.2.2 s]; exact and_congr_left' ((normalizes_inv i.1).1 s)
theorem up {g} (i : ∀ s ∈ U.J, g⁻¹ * s * g ∈ U.J) (k : W ∈ v.P) (k' : g • W ∈ v.P) : g (v.t - X.c (X.ev W v.t)) / (v.t - X.c (X.ev (g • W) v.t)) ∈ g • W := by
  rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
  refine div_le_one_of_le₀ (valuation_le_valuation_sub_ev h.hp h.vx.1 (h.uh.trans h.lh) (l1_cs U).2 k'.1 (h.un k') (fun s j => g.symm_apply_eq.1 ?_) (valuation_smul_apply_lt_one_iff.2 (valuation_sub_placeValue_lt_one k.1.1 k.1.2.1))) zero_le
  exact (map_sub (g⁻¹ * s * g) _ _).trans (by simp only [mem_Fx_insert_Cs_iff.1 (h.lh (h.uh (i s j)))])
end VertexSubgroupData
omit h
end ProPGrothendieck.CurvesOverTowers
