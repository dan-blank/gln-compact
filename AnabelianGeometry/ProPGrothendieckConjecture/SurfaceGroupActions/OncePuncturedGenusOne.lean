import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HyperbolicCurveGroup

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower
def F2 (p : ℕ) {Q : Type} [Group Q] [TopologicalSpace Q] (a b : Fin 1 → Q) : Prop :=
  ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ α β : Fin 1 → P, ∃! t : Q →* P, IsLocallyConstant t ∧ t ∘ a = α ∧ t ∘ b = β
end ProPGrothendieck.SurfaceActionLimitTower
