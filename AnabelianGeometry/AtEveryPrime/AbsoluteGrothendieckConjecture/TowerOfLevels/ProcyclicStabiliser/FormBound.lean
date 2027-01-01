import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ProcyclicStabiliser.FormBound
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ProcyclicStabiliser.ExtensionByZero
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaEquivariance.Equivariance


namespace AbsoluteGrothendieck.LevelTower.Ee
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.DeterminantFactorization AbsoluteGrothendieck.LevelTower.Dc
variable {X : CtxAtEveryPrime p}

theorem abH_ab_coord₂_atEveryPrime (M : L0.ModAtEveryPrime X) (hM : M.IsFull) (i : Fin M.h) : AbH p X.ρ M.V fun v => M.ab v i :=
  ⟨genusZero_isHom_ab_coord_atEveryPrime M i, fun v hv => congrFun ((hM v).2 hv) i⟩

theorem exists_eq_sum_ab_coord_of_abH_atEveryPrime (M : L0.ModAtEveryPrime X) (hM : M.IsFull) {l : X.F → ℤ_[p]} (hl : AbH p X.ρ M.V l) :
    ∃ a : Fin M.h → ℤ_[p], ∀ v ∈ M.V, l v = ∑ i, M.ab v i * a i := by
  classical
  obtain ⟨c, hc⟩ := HodgeTateAction.ht_factor M.ex.1 (genusZero_isHom_ab_coord_atEveryPrime M) (genusZero_exists_mem_ab_eq_atEveryPrime M) (Xx.zc_comp_isHom_mem_HC_atEveryPrime hl.1) fun v hv => by
    rw [hl.2 v ((hM v).1 hv), map_zero]
  choose w hw hw' using fun i => genusZero_exists_mem_ab_eq_atEveryPrime M (Pi.single i 1)
  have e : ∀ v : M.V, GaussFieldAbelConverse.zc p (l v) = form c (M.ab v) := fun v =>
    (hc v).trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)
  have hinj : Function.Injective (GaussFieldAbelConverse.zc p) := (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
  refine ⟨fun i => l (w i), fun v hv => hinj ?_⟩
  rw [e ⟨v, hv⟩, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, e ⟨w i, hw i⟩, hw', form_single_one₇]

theorem norm_functional_form_le_mul_atEveryPrime {V : Subgroup X.F} {Ω : Type} [NormedField Ω] [NormedAlgebra ℂ_[p] Ω] [IsUltrametricDist Ω]
    (Y : ContinuousPadicComplexHoms p V →ₗ[ℂ_[p]] Ω) {h : ℕ} (L : X.F → Fin h → ℤ_[p]) (hL : ∀ i, IsHom p V fun v => L v i) (B D : ℝ)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hY : ∀ i (φ : ContinuousPadicComplexHoms p V), (∀ v : V, (φ : V → ℂ_[p]) v = GaussFieldAbelConverse.zc p (L v i)) → ‖Y φ‖ ≤ B)
    (c : Fin h → ℂ_[p]) (hc : ∀ i, ‖c i‖ ≤ D) (φ : ContinuousPadicComplexHoms p V) (hφ : ∀ v : V, (φ : V → ℂ_[p]) v = form c (L v)) :
    ‖Y φ‖ ≤ D * B := by
  let ψ : Fin h → ContinuousPadicComplexHoms p V := fun i => ⟨_, Xx.zc_comp_isHom_mem_HC_atEveryPrime (hL i)⟩
  have e : φ = ∑ i, c i • ψ i := Subtype.ext (funext fun v => by simp [ψ, hφ v, form, mul_comm])
  rw [e, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
  rw [map_smul, norm_smul]
  exact mul_le_mul (hc j) (hY j _ fun _ => rfl) (norm_nonneg _) hD

end

end AbsoluteGrothendieck.LevelTower.Ee
