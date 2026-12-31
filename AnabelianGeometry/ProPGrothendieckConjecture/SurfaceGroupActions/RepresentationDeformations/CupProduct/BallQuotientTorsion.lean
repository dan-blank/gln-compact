import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.CocycleValueNaturality
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.GoodThickening
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.ChartConditions

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions

theorem cc_lc {Q D : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
    (f : Q × Q → D) (hf : IsLocallyConstant f) :
    ∃ N : Subgroup Q, IsOpen (N : Set Q) ∧ N.Normal ∧ ∀ x y, ∀ n ∈ N, ∀ m ∈ N, f (x * n, y * m) = f (x, y) := by
  have h1 : ∀ z : Q × Q, ∃ U : OpenNormalSubgroup Q, ∀ q ∈ U, ∀ q' ∈ U, f (z.1 * q, z.2 * q') = f z := by
    intro z
    have o : IsOpen ((fun w : Q × Q => (z.1 * w.1, z.2 * w.2)) ⁻¹' {w | f w = f z}) :=
      (hf.isOpen_fiber (f z)).preimage ((continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd))
    obtain ⟨u, v, hu, hv, u1, v1, s⟩ := isOpen_prod_iff.1 o 1 1 (by simp)
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hu.inter hv) ⟨u1, v1⟩
    exact ⟨U, fun q hq q' hq' => s (Set.mk_mem_prod (hU hq).1 (hU hq').2)⟩
  choose U hU using h1
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun z : Q × Q => {w : Q × Q | z.1⁻¹ * w.1 ∈ U z ∧ z.2⁻¹ * w.2 ∈ U z})
    (fun z => ((U z).isOpen.preimage (continuous_const.mul continuous_fst)).inter ((U z).isOpen.preimage (continuous_const.mul continuous_snd)))
    (fun w _ => Set.mem_iUnion.2 ⟨w, show w.1⁻¹ * w.1 ∈ U w ∧ w.2⁻¹ * w.2 ∈ U w by rw [inv_mul_cancel, inv_mul_cancel]; exact ⟨one_mem _, one_mem _⟩⟩)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := ⋂ z ∈ t, (U z : Set Q))
    (isOpen_biInter_finset fun z _ => (U z).isOpen) (Set.mem_iInter₂.2 fun z _ => one_mem (U z))
  refine ⟨N.toSubgroup, N.isOpen, N.isNormal', fun x y n hn m hm => ?_⟩
  obtain ⟨z, zt, h1, h2⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ (x, y)))
  have hn' : n ∈ U z := Set.mem_iInter₂.1 (hN hn) z zt
  have hm' : m ∈ U z := Set.mem_iInter₂.1 (hN hm) z zt
  have a1 := hU z _ (mul_mem h1 hn') _ (mul_mem h2 hm')
  have a2 := hU z _ h1 _ h2
  simp only [mul_assoc, mul_inv_cancel_left] at a1 a2
  rw [a1, a2]

end ProPGrothendieck.SurfaceGroupOuterActions.B
