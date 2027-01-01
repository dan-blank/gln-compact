import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PairOfClosedGroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointExistence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Tower
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.AbelRelationStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.AbelConverse.ClassCoboundary
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.AbelConverse.Conclusion
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.AbelConverse.EtaMultiples
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.AbelConverse.LevelData
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.AbelConverse.AbelRelationFiniteExtension


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.AbelRelationFiniteExtension
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Lr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Lv Matrix
noncomputable section
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 (Ctx Pt)
open AbsoluteGrothendieck.PointsSpecialisationsForms (IsGenericHyperplaneSection)
variable {p : ℕ} [Fact p.Prime]

def visiblePointsFinite {X : Ctx p} (M : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Mod X) (z : Pt M) : Prop :=
  ∃ (δ : ℕ) (Y : Fin δ → Fin (M.d + 1) → z.G.CC), δ < M.R ∧ IsGenericHyperplaneSection p z.G.θ Y ∧
      (∀ y, z.IsVisiblePoint₂ y ↔ y ≠ 0 ∧ ∃ (i : Fin δ) (la : z.G.CC), y = la • Y i) ∧
      ∀ y, z.IsVisiblePoint₂ y → ∀ XX, z.Reps XX → ∃ (g : Fin (M.d + 1) → L0.Rat p y) (v : L0.Rat p y),
        ∀ (φ : L0.Rat p y →ₐ[ℂ_[p]] z.G.CC) (y' : Fin (M.d + 1) → z.G.CC), z.IsVisiblePoint₂ y' →
        (∀ (j k : Fin (M.d + 1)) (r : L0.Rat p y), (r : z.G.CC) = y j / y k → φ r = y' j / y' k) →
        ∀ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC)
          (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (D : Fin (M.d + 1) → z.G.CC → z.G.CC), isLogDerivations (z.G.ext hL) D →
          (∀ r, φ r ∈ L) → ∀ j k,
            z.G.frm (z.c j) (fun i => z.etaAt XX y' i k) * z.G.θ k = φ (g j) * D k (φ v)

theorem abel_converse_data_of_isFull (h0 : AbelRelation p) (X : Ctx p) (hNS : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.NoStableNoncuspidalClass p X.ρ X.x) (M : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Mod X) (z : Pt M)
    (hF : M.IsFull) : ab_P z := by
  refine ⟨0, 1, Fin.elim0, ⊤, isOpen_univ, one_ne_zero, fun e => e.elim0, fun _ _ _ e => e.elim0,
    fun XX hXX j k => ?_⟩
  have e1 : ∑ y ∈ XX, (z.m y : z.G.CC) * z.E y j k =
      ∑ i, z.G.io (z.c j i) * ∑ y ∈ XX, (z.m y : z.G.CC) * z.eta y i k := by
    simp only [Pt.E, AbsoluteGrothendieck.L0.GaussField₂.frm, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => by ring
  rw [e1]
  simp [h0 X hNS M z hF XX hXX]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.AbelRelationFiniteExtension
