import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.Statement

namespace AbsoluteGrothendieck.DepthThreeHigherOrderDivision

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def surfaceRelatorClosure {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] {g : ℕ}
    (gen : Fin g × Fin 2 → V) : Subgroup V :=
  (Subgroup.normalClosure ({w21_x gen} : Set V)).topologicalClosure

def isSpecialRelatorLift (H0 : Subgroup (padicInertiaSubgroup p)) {V : Type} [Group V] [TopologicalSpace V]
    [IsTopologicalGroup V] {g : ℕ} (gen : Fin g × Fin 2 → V) (ρ : H0 →* MulAut V)
    (e : Multiplicative ℤ_[p] →* V) : Prop :=
  ∀ σ : H0, (∀ v : V, ρ σ v ∈ surfaceRelatorClosure gen ↔ v ∈ surfaceRelatorClosure gen) ∧
    ρ σ (w21_x gen) * (e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))))⁻¹ ∈
      (⁅surfaceRelatorClosure gen, surfaceRelatorClosure gen⁆ : Subgroup V).topologicalClosure

end

end AbsoluteGrothendieck.DepthThreeHigherOrderDivision
