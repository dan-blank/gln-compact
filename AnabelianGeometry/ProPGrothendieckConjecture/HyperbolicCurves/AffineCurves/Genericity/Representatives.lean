import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Genericity.LeastOrder

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem exists_linearIndependent_derivationValuesFree (dg : PlacesOfLargeDegree) (hp : p ≠ 2) {t : X.Ω} (ht : Transcendental (Qb p) t) (n : ℕ) (T : Finset ℂ_[p]) {C : Set (Qb p)} (f : C.Finite) :
    ∃ a : Fin n → Qb p, LinearIndependent (IntermediateField.adjoin ℚ_[p] (T : Set ℂ_[p])) (fun i => (a i : ℂ_[p])) ∧ derivationValuesFree C a := by
  have li := ((Polynomial.basisMonomials (Qb p)).linearIndependent.map' (Polynomial.aeval t).toLinearMap
    (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 ht))).comp _ (Fin.val_injective (n := n))
  obtain ⟨_, V, ⟨-, h⟩, -⟩ := (dg p X hp t ∅ n _ T ht Set.finite_empty li).nonempty
  obtain ⟨θ, h⟩ : ∃ θ : Fin n → Qb p, LinearIndependent (IntermediateField.adjoin ℚ_[p] (T : Set ℂ_[p])) fun i => (θ i : ℂ_[p]) := ⟨_, h⟩
  have : Uncountable ℚ_[p] := Cardinal.aleph0_lt_mk_iff.1 (Cardinal.aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_nontriviallyNormedField _))
  obtain ⟨v, hv⟩ := exists_derivationValuesFree (algebraMap ℚ_[p] (Qb p)) n _ (f.union (Set.finite_range θ))
  have v0 : ∀ i, v i ≠ 0 := fun i z => by
    obtain ⟨δ, -, d⟩ := hv 1
    simpa [z] using d i
  refine ⟨fun i => algebraMap _ _ (v i) * θ i, ?_, fun b => ?_⟩
  · convert h.units_smul fun i => Units.mk0 _ ((map_ne_zero (algebraMap ℚ_[p] _)).2 (v0 i)) using 1
    funext i
    exact coe_Qb_mul _ _
  · obtain ⟨δ, d1, d2⟩ := hv (b / θ)
    refine ⟨δ, fun c m => d1 c (.inl m), fun i => ?_⟩
    have : θ i ≠ 0 := fun z => h.ne_zero i (by rw [z, coe_Qb_eq_algebraMap, map_zero])
    rw [Derivation.leibniz, d1 _ (.inr ⟨i, rfl⟩), show δ (algebraMap _ _ (v i)) = _ from d2 i, smul_zero, zero_add, smul_eq_mul, Pi.div_apply, mul_div_cancel₀ _ this]
theorem exists_fin_representatives_of_equivalence {P : Type} (Z : P → Prop) {r : P → P → Prop} (e : Equivalence r) {R : Set P} (f : R.Finite) (h : ∀ V, Z V → ∃ W ∈ R, r W V) (c : ∀ V W, r V W → Z V → Z W) :
    ∃ (m : ℕ) (V : Fin m → P), (∀ W, Z W ↔ ∃ i, r (V i) W) ∧ ∀ i j, r (V i) (V j) → i = j := by
  let s : Setoid P := ⟨r, e⟩
  obtain ⟨m, q, i, hq⟩ := ((f.image (Quotient.mk s)).subset (t := Quotient.mk s '' {V | Z V}) (by
    rintro _ ⟨V, z, rfl⟩
    obtain ⟨W, m, k⟩ := h V z
    exact ⟨W, m, Quotient.sound k⟩)).fin_param
  refine ⟨m, fun j => (q j).out, fun W => ⟨fun z => ?_, fun ⟨j, k⟩ => ?_⟩, fun a b k => i (Quotient.out_equiv_out.1 k)⟩
  · obtain ⟨j, k⟩ := hq.ge ⟨W, z, rfl⟩
    exact ⟨j, Quotient.eq_mk_iff_out.1 k⟩
  · obtain ⟨V, z, o⟩ := hq.le ⟨j, rfl⟩
    exact c _ _ k (c _ _ (Quotient.mk_eq_iff_out.1 o) z)
end ProPGrothendieck.HyperbolicCurves
