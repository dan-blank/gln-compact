import AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.DualityStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.GaloisStability

namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.CuspsJetsWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base Cap IsQuotientJetFunctional)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {ρ : H0 →* MulAut F}

theorem bdeg_fst_add_snd_eq_degree {R : ℕ} {w : Fin R → ℕ} (s : Fin R →₀ ℕ) : (exponentBidegree w s).1 + (exponentBidegree w s).2 = s.degree := by
  rw [Finsupp.degree_eq_sum]
  simp only [exponentBidegree, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

theorem mem_polyDifference_iff_jet_functional (hFr : FrameExists p) (hC : Ctx p ρ) {V : Subgroup F} (hV : V.Normal) (hVo : IsOpen (V : Set F))
    (hN : (ClosedNormalSubgroupData.N : Subgroup F) ≤ V) (j : ℕ) (f : F → ℂ_[p]) : f ∈ CuspQuotientBidegreeFunctionals p ρ V (TotalDegreeBelow j) ↔ IsQuotientJetFunctional p ClosedNormalSubgroupData.N V j f := by
  obtain ⟨H, R, x, w, -, -, -, hx, ⟨hx0, hsp⟩, -, hq⟩ := hFr H0 F ρ hC V hV hVo
  obtain ⟨hP, R', b, μ, hb, hμ⟩ := hC.2.2 V hVo
  have e : ∀ h, h ∈ BidegreeSpan p ρ V (TotalDegreeBelow j) ↔ h ∈ polynomialFunctions₂ x j := fun h => by
    rw [hq]
    exact exists_congr fun Φ => and_congr_left' (forall₂_congr fun s _ => by
      rw [← bdeg_fst_add_snd_eq_degree (w := w) s]; rfl)
  have e2 : f ∈ CuspQuotientBidegreeFunctionals p ρ V (TotalDegreeBelow j) ↔ f ∈ polynomialDifferenceFunctions x j :=
    and_congr_right' (and_congr_right' (forall_congr' fun y => e _))
  rw [e2]
  exact ⟨E_jet hN (fun i => (hx i).2.1) hx0, jet_E hVo hP hb hμ hN hsp⟩

omit [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem action_mem_cusp_subgroup (hN : ∀ σ : H0, ∀ r ∈ (ClosedNormalSubgroupData.N : Subgroup F), ρ σ r ∈ (ClosedNormalSubgroupData.N : Subgroup F)) (σ : padicInertiaSubgroup p) {r : F}
    (hr : r ∈ (ClosedNormalSubgroupData.N : Subgroup F)) : ac p ρ σ r ∈ (ClosedNormalSubgroupData.N : Subgroup F) := by
  unfold ac
  split_ifs
  exacts [hN _ r hr, hr]

omit [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] in
theorem action_map_mul (σ : padicInertiaSubgroup p) (y z : F) : ac p ρ σ (y * z) = ac p ρ σ y * ac p ρ σ z := by
  unfold ac
  split_ifs
  exacts [map_mul _ _ _, rfl]

omit [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem kil_senOperator_apply (hp : p ≠ 2) (hN : ∀ σ : H0, ∀ r ∈ (ClosedNormalSubgroupData.N : Subgroup F), ρ σ r ∈ (ClosedNormalSubgroupData.N : Subgroup F))
    {T : Module.End ℂ_[p] (F → ℂ_[p])} (hT : IsSen p (ac p ρ) T) {f : F → ℂ_[p]} (hf : f ∈ Fn p (ac p ρ))
    (hk : FactorsThroughCuspQuotient f) : FactorsThroughCuspQuotient (T f) := by
  let a : padicInertiaSubgroup p → F × (ClosedNormalSubgroupData.N : Subgroup F) → F × (ClosedNormalSubgroupData.N : Subgroup F) :=
    fun σ z => (ac p ρ σ z.1, ⟨ac p ρ σ z.2, action_mem_cusp_subgroup hN σ z.2.2⟩)
  obtain ⟨T', hT'⟩ := SenOperatorExistence.ext_main p hp _ a
  have h1 := (FiniteFunctionAlgebra.senOperatorEquivariance_holds p hp F _ (ac p ρ) a T T' (fun z => z.1 * z.2) ⊤ isOpen_univ
    (fun σ _ z => (action_map_mul σ _ _).symm) hT hT' f hf).2
  have h2 := (FiniteFunctionAlgebra.senOperatorEquivariance_holds p hp F _ (ac p ρ) a T T' (fun z => z.1) ⊤ isOpen_univ (fun σ _ z => rfl) hT hT' f hf).2
  have e : (f ∘ fun z : F × (ClosedNormalSubgroupData.N : Subgroup F) => z.1 * z.2) = f ∘ fun z => z.1 := funext fun z => hk _ _ z.2.2
  rw [e, h2] at h1
  intro y r hr
  exact (congrFun h1 (y, ⟨r, hr⟩)).symm

end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.CuspsJetsWeights
