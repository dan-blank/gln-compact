import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.WeightDecomposition.WeightSplitting
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.WeightDecomposition.OpenSubgroupInvariants

namespace AbsoluteGrothendieck.LevelTower.Dc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem form_single_one₇ {h : ℕ} (c : Fin h → ℂ_[p]) (i : Fin h) : form c (Pi.single i (1 : ℤ_[p])) = c i := by
  classical
  simp only [form]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
  simp

theorem form_sum_smul₅ {h : ℕ} {ι : Type} [Fintype ι] (la : ι → ℂ_[p]) (c : ι → Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) :
    form (∑ j, la j • c j) a = ∑ j, la j * form (c j) a := by
  simp only [form, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem genusZero_exists_mem_ab_eq {X : Ctx p} (M : L0.Mod X) (a : M.B) : ∃ v ∈ M.V, M.ab v = a := by
  obtain ⟨-, -, act, c, up, U, hP, -⟩ := M.ex
  exact hP.2.2.2.1 a

theorem genusZero_isHom_ab_coord {X : Ctx p} (M : L0.Mod X) (i : Fin M.h) : IsHom p M.V fun y => M.ab y i := by
  obtain ⟨-, -, act, c, up, U, hP, -⟩ := M.ex
  exact hP.2.2.1 i

theorem coeff_eq_zero_of_form_relation₂ {X : Ctx p} {M : L0.Mod X} (z : Pt M) (la : Fin (M.d + 1) → ℂ_[p])
    (h : ∀ v ∈ M.V, ∑ j, la j * form (z.c j) (M.ab v) = 0) : la = 0 := by
  refine funext (Fintype.linearIndependent_iff.mp z.c_ind la (funext fun i => ?_))
  obtain ⟨v, hv, e⟩ := genusZero_exists_mem_ab_eq M (Pi.single i 1)
  have := h v hv
  rw [e, ← form_sum_smul₅, form_single_one₇] at this
  exact this

end
end AbsoluteGrothendieck.LevelTower.Dc
