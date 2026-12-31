import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.DenseActionStatements
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.Levels
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.FiniteBranchPoints
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.M
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension IntermediateField Polynomial
open ProPGrothendieck.SurfaceActionWeightCriterion (LiesOverGaussPoint ClosedProPSurfaceGroup)
section
variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] {x : L}

theorem gaussPoint_mem_of_mem_adjoin_simple (ga : GaussPoints₂) (ht : Transcendental K x) {O : ValuationSubring K} {R R' : ValuationSubring L} (h : LiesOverGaussPoint O x R) (h' : LiesOverGaussPoint O x R')
    {u : L} (a : u ∈ K⟮x⟯) (b : u ∈ R) : u ∈ R' := by
  obtain ⟨g, g1, -⟩ := (ga K L x ht O).2 R h
  obtain ⟨g', -⟩ := (ga K L x ht O).2 R' h'
  obtain ⟨f, q, c, d, rfl⟩ := g1 u a b
  have e : R'.valuation (aeval x q) = 1 := le_antisymm
    ((R'.valuation_le_one_iff _).2 ((g' q).1.2 ((g q).1.1 ((R.valuation_le_one_iff _).1 d.le))))
    (not_lt.1 fun s => d.not_lt ((g q).2.2 ((g' q).2.1 s)))
  rw [← R'.valuation_le_one_iff, map_div₀, e, div_one, R'.valuation_le_one_iff]
  exact (g' f).1.2 ((g f).1.1 c)

theorem exists_finset_gaussPoint_unique_on_adjoin (ga : GaussPoints₂) (gu : PowerBasisAtGaussPoints) (ht : Transcendental K x) {z : L} (hz : IsAlgebraic K⟮x⟯ z) : ∃ c : Finset K, ∀ (O : ValuationSubring K) R R', (c : Set K) ⊆ O →
    LiesOverGaussPoint O x R → LiesOverGaussPoint O x R' → ∀ u ∈ K⟮x, z⟯, u ∈ R → u ∈ R' := by
  obtain ⟨c, h⟩ := gu K L x ht z hz
  refine ⟨c, fun O R R' s a b u m n => ?_⟩
  obtain ⟨f, e, rfl⟩ := (h O R s a).2 u m n
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (gaussPoint_mem_of_mem_adjoin_simple ga ht a b (f.coeff i).2 (e i)) (pow_mem (h O R' s b).1 _)

omit [IsAlgClosed K] in
theorem eq_of_tame_inertia_pow_apply_eq (R : ValuationSubring L) (σ : RingAut L) (hσ : ∀ a, σ (algebraMap K L a) = algebraMap K L a) (i : IsInertiaMap R σ)
    (s : ∀ z : L, z ≠ 0 → ∃ a, R.valuation (algebraMap K L a * z) = 1) {n : ℕ} (hn : R.valuation n = 1) {w : L} (e : (σ ^ n) w = w) : σ w = w := by
  have h1 : ∀ z : L, z ≠ 0 → R.valuation (σ z - z) < R.valuation z := fun z a => by
    obtain ⟨c, b⟩ := s z a
    have := i _ ((R.valuation_le_one_iff _).1 b.le)
    rw [map_mul, hσ, ← mul_sub, ← b, map_mul, map_mul] at this
    exact lt_of_mul_lt_mul_left' this
  have h2 : ∀ (m : ℕ) (z : L), z ≠ 0 → R.valuation ((σ ^ m) z - z) < R.valuation z := fun m => by
    induction m with
    | zero => intro z a; simpa [pos_iff_ne_zero] using a
    | succ m ih =>
      intro z a
      have b := ih (σ z) (by simpa using a)
      rw [R.valuation.map_eq_of_sub_lt (h1 z a)] at b
      have := R.valuation.map_add_lt b (h1 z a)
      rwa [sub_add_sub_cancel, ← RingAut.mul_apply, ← pow_succ] at this
  by_contra h
  have v := sub_ne_zero.2 h
  have h3 : ∑ m ∈ Finset.range n, (σ ^ m) (σ w - w) = 0 := by
    have := Finset.sum_range_sub (fun m => (σ ^ m) w) n
    simp only [e, pow_zero, RingAut.one_apply, sub_self] at this
    rw [← this]
    exact Finset.sum_congr rfl fun m _ => by rw [map_sub, pow_succ, RingAut.mul_apply]
  have := R.valuation.map_sum_lt (s := Finset.range n) ((R.valuation.ne_zero_iff).2 v) fun m _ => h2 m _ v
  rw [Finset.sum_sub_distrib, h3, zero_sub, Valuation.map_neg, Finset.sum_const, Finset.card_range, nsmul_eq_mul, map_mul, hn, one_mul] at this
  exact this.false
end
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (T : ProPGrothendieck.BranchedGaloisCover k Y.Q)

theorem isAlgebraic_and_exists_primitive_element_fixed_field (hT : T.IsFreeOnPlacesWithGenus Y.g) {x : T.KK} (hx : x ∈ fx k T.af ⊤) (ht : Transcendental k x) (N : OpenSubgroup Y.Q) :
    (∀ u ∈ fx k T.af N, IsAlgebraic k⟮x⟯ u) ∧ ∃ z ∈ fx k T.af N, fx k T.af N ≤ k⟮x, z⟯ := by
  obtain ⟨M, -, -, -, -, d, -⟩ := SurfaceActionWeightCriterion.towerLevelFields_holds p Y k T hT x hx ht N
  have a : k⟮x⟯ ≤ fx k T.af ⊤ := adjoin_simple_le_iff.2 hx
  have b := a.trans (tower_fixedField_top_le T N)
  have : FiniteDimensional k⟮x⟯ (extendScalars b) := by
    refine Module.finite_of_finrank_pos ?_
    rw [← relfinrank_eq_finrank_of_le b, ← relfinrank_mul_relfinrank a (tower_fixedField_top_le T N), relfinrank_eq_finrank_of_le (tower_fixedField_top_le T N), (tower_finrank_level_eq_index T _ N.isOpen).2, mul_comm, ← d]
    exact Module.finrank_pos
  refine ⟨fun u m => (Algebra.IsAlgebraic.isAlgebraic (R := k⟮x⟯) (⟨u, m⟩ : extendScalars b)).algHom (extendScalars b).val, ?_⟩
  obtain ⟨z, hz⟩ := Field.exists_primitive_element k⟮x⟯ (extendScalars b)
  have f : extendScalars b = k⟮x⟯⟮z.1⟯ := by rw [← lift_adjoin_simple, hz, lift_top]
  refine ⟨z, z.2, fun u m => ?_⟩
  rw [← adjoin_simple_adjoin_simple]
  exact f.le m

end

end ProPGrothendieck.MarkedExtensions₂.M
