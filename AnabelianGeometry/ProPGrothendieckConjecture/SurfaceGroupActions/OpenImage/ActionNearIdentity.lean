import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageStatements
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.RestrictedGroup
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.Reduction
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.TowerTheorems
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.FixedFieldAction

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionFirstCase
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.OpenSubgroupCriterionThirdCase
theorem exists_finset_stabilizer_subset_of_ker {E G X : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [Group G] [MulAction G X] (Φ : E →* G) (h : ∀ z : X, IsOpen {e | Φ e • z = z})
    (R : E → Prop) (o : IsClosed {e | ¬ R e}) (k : ∀ e, (∀ z : X, Φ e • z = z) → R e) : ∃ D : Finset X, ∀ e, (∀ z ∈ D, Φ e • z = z) → R e := by
  obtain ⟨D, hD⟩ := o.isCompact.elim_finite_subcover (fun z : X => {e | Φ e • z = z}ᶜ)
    (fun z => (((MulAction.stabilizer G z).comap Φ).isClosed_of_isOpen (h z)).isOpen_compl) fun e m => by
      by_contra c
      exact m (k e fun z => by_contra fun n => c (Set.mem_iUnion.2 ⟨z, n⟩))
  refine ⟨D, fun e m => by_contra fun n => ?_⟩
  obtain ⟨z, hz, c⟩ := Set.mem_iUnion₂.1 (hD n)
  exact c (m z hz)
theorem exists_commute_up_to_inner_conj {Q : Type} [Group Q] {a b k k' : MulAut Q} {u v : Q} (h1 : k' * a = a * k * MulAut.conj u) (h2 : k' * b = b * k * MulAut.conj v) (w : Q) :
    ∃ q, a⁻¹ * b * MulAut.conj w * k = k * (a⁻¹ * b * MulAut.conj w) * MulAut.conj q := by
  have : (MulAut.conj (G := Q)).range.Normal := ⟨by
    rintro _ ⟨q, rfl⟩ c
    exact ⟨c q, MulEquiv.ext fun y => by simp⟩⟩
  let m := QuotientGroup.mk' (MulAut.conj (G := Q)).range
  have z : ∀ q, m (MulAut.conj q) = 1 := fun q => (QuotientGroup.eq_one_iff _).2 ⟨q, rfl⟩
  replace h1 := congrArg m h1
  replace h2 := congrArg m h2
  simp only [map_mul, z, mul_one] at h1 h2
  obtain ⟨q, hq⟩ := (QuotientGroup.eq_one_iff _).1 (show m ((k * (a⁻¹ * b * MulAut.conj w))⁻¹ * (a⁻¹ * b * MulAut.conj w * k)) = 1 by
    simp only [map_mul, map_inv, z, mul_one]
    rw [mul_assoc (m a)⁻¹, ← h2, eq_mul_inv_of_mul_eq h1]
    group)
  exact ⟨q, by rw [hq, mul_inv_cancel_left]⟩
theorem exists_finset_lifts_act_near_identity {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] (T : BranchedGaloisCover k Q) (N : OpenSubgroup Q) :
    ∃ B : Finset T.KK, ∀ σ τ κ B', B ⊆ B' → T.LiesOverWithActionFixing σ τ κ B' → ∀ d, (κ d)⁻¹ * d ∈ N := by
  obtain ⟨D, hD⟩ := exists_finset_stabilizer_subset_of_ker T.af T.lin.2 (· ∈ N) N.isOpen.isClosed_compl fun d h => by
    rw [show d = 1 from T.inj ((RingEquiv.ext h).trans (map_one _).symm)]; exact N.one_mem
  have f := D.finite_toSet.biUnion fun z _ => (isLocallyConstant_orbit_map₂ T.lin.2 z).range_finite
  refine ⟨f.toFinset, fun σ τ κ B' s o d => hD _ fun z hz => ?_⟩
  have m : ∀ d, τ (T.af d z) = T.af d z := fun d => o.2.2 _ (s (f.mem_toFinset.2 (Set.mem_biUnion hz ⟨d, rfl⟩)))
  have m1 := m 1
  rw [map_one, RingAut.one_apply] at m1
  show T.af _ z = z
  rw [map_mul, RingAut.mul_apply, ← m d, o.2.1, m1, ← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, RingAut.one_apply]
end ProPGrothendieck.OpenSubgroupCriterionFirstCase
