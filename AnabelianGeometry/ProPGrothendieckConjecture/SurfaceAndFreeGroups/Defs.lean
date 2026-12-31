import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.ProPGroup
import AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupStatement

noncomputable section
namespace ProPGrothendieck.SurfaceGroupCocycleLayers
open ProPGrothendieck.SurfaceActionLimitTower
def IsSurfaceOrFreeGroup (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] : Prop := (∃ (g : ℕ) (a b : Fin g → Q), IsProPSurfaceGroup p a b) ∨ ∃ (r : ℕ) (a : Fin r → Q), IsFreeProPOn₃ p a
end ProPGrothendieck.SurfaceGroupCocycleLayers
