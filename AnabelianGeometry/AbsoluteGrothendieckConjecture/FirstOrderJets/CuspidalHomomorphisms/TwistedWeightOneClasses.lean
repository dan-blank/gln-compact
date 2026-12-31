import AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspidalHomomorphisms.VanishingOnCusps
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.DemushkinWeights.WeightOrthogonality
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.CrossedHomExistence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightsAtCusps.IsotypicProjection

namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorOnFunctions
open AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets Topology
noncomputable section
open Module AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights
variable {p : ℕ} [Fact p.Prime] {B : Base p} (c : Cap p B)

theorem rank_le_succ_of_span_homPsiPart {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] {V M : Subgroup F} (hMV : M ≤ V) (hVo : IsOpen (V : Set F))
    (hMo : IsOpen (M : Set F)) (hN : ∀ v ∈ V, ∀ u ∈ M, v * u * v⁻¹ ∈ M) {ψ : V →* ℂ_[p]ˣ}
    (hψ : IsPPowerOrderChar p V ψ) (hψM : ∀ u : M, ψ ⟨u, hMV u.2⟩ = 1) {d : ℕ} {b : Fin d → V}
    (hb : IsFreeProPBasis p V d b) {e : ℕ} (f : Fin e → M → ℂ_[p])
    (hsp : ∀ h ∈ homPsiPart p hN ψ, ∃ a : Fin e → ℂ_[p], ∑ i, a i • f i = h) : d ≤ e + 1 := by
  classical
  have hres := crossedHom_restriction_iso_psiPart p F V M hMV hVo hMo hN ψ hψ hψM
  choose Φ hZ hΦ using fun j : Fin d => AbsoluteGrothendieck.FreeProPHodgeTateWeights.RootsOfUnityAffineGroup₂.cross_exists hb ψ hψ (Pi.single j 1)
  have hli : LinearIndependent ℂ_[p] Φ := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    simpa [hΦ, Pi.single_apply] using congrFun ha (b j)
  let t : M → V := fun u => ⟨u, hMV u.2⟩
  let L := Fintype.linearCombination ℂ_[p] Φ
  have hL : ∀ a, L a ∈ crossedHomSubmodule p V ψ := fun a => by
    rw [Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hZ l)
  let R := (LinearMap.funLeft ℂ_[p] ℂ_[p] t).comp L
  have hran : LinearMap.range R ≤ Submodule.span ℂ_[p] (Set.range f) := by
    rintro _ ⟨a, rfl⟩
    refine (Submodule.mem_span_range_iff_exists_fun _).2 (hsp _ ⟨⟨(hL a).1.comp
      (Continuous.subtype_mk continuous_subtype_val _), fun u v => ?_⟩, fun v u => ?_⟩)
    · have := (hL a).2 (t u) (t v)
      rwa [hψM, Units.val_one, one_mul] at this
    · exact AbsoluteGrothendieck.CrossedProductTowers.WeightsAtCusps.crossedHom_conj_of_char_eq_one₃ (hL a) v (t u) (hψM u)
  have hker : (LinearMap.ker R).map L ≤ coboundarySubmodule p V ψ := by
    rintro _ ⟨a, ha, rfl⟩
    exact (hres.1 _ (hL a)).1 fun u => congrFun ha u
  have : FiniteDimensional ℂ_[p] (coboundarySubmodule p V ψ) := FiniteDimensional.span_singleton _ _
  have : FiniteDimensional ℂ_[p] (Submodule.span ℂ_[p] (Set.range f)) :=
    FiniteDimensional.span_of_finite _ (Set.finite_range _)
  have h1 := (Submodule.finrank_mono hker).trans (finrank_span_le_card _)
  have h2 := (Submodule.finrank_mono hran).trans (finrank_range_le_card f)
  rw [← (Submodule.equivMapOfInjective L hli.fintypeLinearCombination_injective _).finrank_eq] at h1
  have h3 := LinearMap.finrank_range_add_finrank_ker R
  simp only [finrank_fintype_fun_eq_card, Fintype.card_fin, Set.toFinset_singleton, Finset.card_singleton] at h1 h2 h3
  omega

end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroup
