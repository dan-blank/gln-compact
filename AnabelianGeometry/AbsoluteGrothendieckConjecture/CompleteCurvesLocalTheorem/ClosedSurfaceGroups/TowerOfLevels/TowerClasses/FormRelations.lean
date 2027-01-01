import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PairOfClosedGroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointExistence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Tower
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.WeightBases

open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 (Ctx)

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Dc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.LevelTower.Dc (weight_one_coeff_eq_zero_of_weight_zero)
variable {p : ℕ} [Fact p.Prime]

theorem weight_one_zero_span_splitting (X : Ctx p) (M : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Mod X) :
    (∀ φ ∈ ContinuousPadicComplexHoms p M.V, ∃ φ1 ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V 1), φ - φ1 ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V 0)) ∧
    Disjoint (Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V 1)) (Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V 0)) := by
  have hG := X.hyp.1
  obtain ⟨H, m, x, w, hHo, hH0, hK, hx, hsp, hli⟩ := exists_weight_eigenbasis_hom X.ρ hG.2.2.1 hG.2.2.2.1 hG.2.2.2.2.2 X.w01 (exists_pair_foxDerivationMatrix₂ M).1
  have hmem : ∀ i, x i ∈ HomsOfWeight₂ p X.ρ M.V (w i) := fun i => ⟨H, hHo, hH0, (hx i).2⟩
  constructor
  · intro φ hφ
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).mp (hsp φ hφ)
    refine ⟨∑ i, if w i = 1 then c i • x i else 0, Submodule.sum_mem _ fun i _ => ?_, ?_⟩
    · split_ifs with h
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (h ▸ hmem i))
      · exact zero_mem _
    · rw [← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun i _ => ?_
      split_ifs with h
      · rw [sub_self]
        exact zero_mem _
      · rw [sub_zero]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ((hx i).1.resolve_right h ▸ hmem i))
  · have hd := hli.disjoint_span_image (s := {i | w i = 1}) (t := {i | w i = 0})
      (Set.disjoint_left.2 fun i h1 h0 => by simp only [Set.mem_ofPred_eq] at h1 h0; omega)
    refine hd.mono (Submodule.span_le.2 fun φ hφ => ?_) (Submodule.span_le.2 fun φ hφ => ?_)
    · obtain ⟨c, h0, rfl⟩ := weight_one_hom_eq_sum_basis p X.ρ SenSplittingMarkedGroup.WeightOneOccurrence.tateTwistNoInvariants_holds hG.1 hHo hH0 hK hx hsp hli φ hφ
      refine Submodule.sum_mem _ fun i _ => ?_
      rcases (hx i).1 with h | h
      · rw [h0 i h, zero_smul]
        exact zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, h, rfl⟩)
    · obtain ⟨H', hH'o, -, hφe⟩ := hφ
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).mp (hsp φ hφe.1)
      have hle : H ⊓ H' ≤ H := inf_le_left
      have hK2 := cl_keeps_mono p X.ρ hle hK
      have hH2o : IsOpen ((H ⊓ H' : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
        rw [Subgroup.coe_inf]; exact hHo.inter hH'o
      have hxw := fun j => weightVector_of_eigenvector p X.ρ (hle.trans hH0) hK2 (cl_eig_mono p X.ρ hle (hx j).2)
      have hφw : SenOperatorOnFunctions.WtA p (acW p X.ρ M.V) (H ⊓ H') 0 (∑ i, c i • x i) := by
        rw [hc]; exact weightVector_of_eigenvector p X.ρ (hle.trans hH0) hK2 (cl_eig_mono p X.ρ inf_le_right hφe)
      rw [← hc]
      refine Submodule.sum_mem _ fun i _ => ?_
      rcases (hx i).1 with h | h
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, h, rfl⟩)
      · rw [weight_one_coeff_eq_zero_of_weight_zero hG.1 _ hH2o x w hxw hli c hφw i h, zero_smul]
        exact zero_mem _

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Dc

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Dc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 (Pt)
open AbsoluteGrothendieck.L0 (form)
open AbsoluteGrothendieck.LevelTower.Dc (form_single_one₇ form_sum_smul₅)
variable {p : ℕ} [Fact p.Prime]

theorem exists_mem_ab_eq₃ {X : Ctx p} (M : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Mod X) (a : M.B) : ∃ v ∈ M.V, M.ab v = a := by
  obtain ⟨-, -, act, c, up, U, hP, -⟩ := (exists_pair_foxDerivationMatrix₂ M)
  exact hP.2.2.2.1 a

theorem isHom_ab_coord₇ {X : Ctx p} (M : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Mod X) (i : Fin M.h) : IsHom p M.V fun y => M.ab y i := by
  obtain ⟨-, -, act, c, up, U, hP, -⟩ := (exists_pair_foxDerivationMatrix₂ M)
  exact hP.2.2.1 i

theorem eq_zero_of_sum_mul_form_ab_eq_zero {X : Ctx p} {M : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Mod X} (z : Pt M) (la : Fin (M.d + 1) → ℂ_[p])
    (h : ∀ v ∈ M.V, ∑ j, la j * form (z.c j) (M.ab v) = 0) : la = 0 := by
  refine funext (Fintype.linearIndependent_iff.mp z.c_ind la (funext fun i => ?_))
  obtain ⟨v, hv, e⟩ := exists_mem_ab_eq₃ M (Pi.single i 1)
  have := h v hv
  rw [e, ← form_sum_smul₅, form_single_one₇] at this
  exact this

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Dc
