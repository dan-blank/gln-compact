import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Statements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.PresentationsHeisenberg
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.OperatorExistence.FiniteDimension
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.WeightsOnInertia
import AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.ActionMatrixDefs

namespace AbsoluteGrothendieck.OpenSubgroupModule.OpenSubgroupAbelianisation
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.L0 (form chi dZ)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  {ρ : H0 →* MulAut F} {V : Subgroup F} {h : ℕ} {act : OpenInertiaAction p h} {ab : F → Fin h → ℤ_[p]}

theorem continuous_padicInt_toCp : Continuous (GaussFieldAbelConverse.zc p) :=
  (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val

theorem ab_form_hom (hab : ∀ i, IsHom p V fun y => ab y i) (c : Fin h → ℂ_[p]) :
    isContinuousHomToCp p V fun v : V => form c (ab v) := by
  refine ⟨continuous_finsetSum _ fun i _ => (continuous_padicInt_toCp.comp (hab i).1.domRestrict).mul continuous_const,
    fun u v => ?_⟩
  simp only [form, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := (hab i).2 _ u.2 _ v.2
  simp only at this
  rw [Subgroup.coe_mul, this, map_add, add_mul]

theorem abelianisation_equivariant (hP : Pair p ρ V act ab) (σ : H0) (hσ : (σ : padicInertiaSubgroup p) ∈ act.G) {v : F} (hv : v ∈ V) :
    ab (ρ σ v) = acZ p act σ (ab v) := funext fun j => OpenGroupFoxCalculus.abelianCoords_action_eq_sum hP σ hσ hv j

theorem ab_eig (hP : Pair p ρ V act ab) {w : ℤ} {c : Fin h → ℂ_[p]} (hc : WtF p act w c) :
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ act.G ∧
      isCyclotomicEigenHom p ρ V H w fun v : V => form c (ab v) := by
  obtain ⟨H, ho, hle, hc⟩ := hc
  refine ⟨H, ho, hle, ab_form_hom hP.2.2.1 c, fun σ hσ u hu => ?_⟩
  show form c (ab (ρ σ u)) = cyclotomicCharPow p σ w * _
  rw [abelianisation_equivariant hP σ (hle hσ) u.2, hc σ hσ, W71.Ex.cyclotomicCharPow_eq_chi_zpow]
  rfl

theorem ab_wt (hP : Pair p ρ V act ab) (w : ℤ) (c : Fin h → ℂ_[p]) :
    WtF p act w c ↔ (fun v : V => form c (ab v)) ∈ HomsOfWeight₂ p ρ V w := by
  constructor
  · intro hc
    obtain ⟨H, ho, hle, he⟩ := ab_eig hP hc
    exact ⟨H, ho, hle.trans hP.1, he⟩
  · rintro ⟨H, ho, hle, -, he⟩
    refine ⟨H ⊓ act.G, ho.inter act.G_open, inf_le_right, fun σ hσ a => ?_⟩
    obtain ⟨v, hv, rfl⟩ := hP.2.2.2.1 a
    have h1 := he ⟨σ, hle hσ.1⟩ hσ.1 ⟨v, hv⟩ ((hP.2.1 ⟨σ, hle hσ.1⟩ hσ.2 v).2 hv)
    rw [← W71.Ex.cyclotomicCharPow_eq_chi_zpow, ← abelianisation_equivariant hP ⟨σ, hle hσ.1⟩ hσ.2 hv]
    exact h1

variable [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

end
end AbsoluteGrothendieck.OpenSubgroupModule.OpenSubgroupAbelianisation
