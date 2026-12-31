import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HyperbolicCurveGroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Defs

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
section
variable (p : ℕ) [Fact p.Prime] {Q E F Ω : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] [Field F] [Field Ω] [Algebra F Ω]
  (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω))
def EdgeGroupConjugates {k : ℕ} (G : CuspidalGraphOfGroups Q k 0) (v : Fin (G.r + 1)) : Set (Set (G.D v)) := insert {1} {H | ∃ b, G.vx b = v ∧ ∃ d ∈ G.D v, H = Subtype.val ⁻¹' Cyc (d * G.y b * d⁻¹)}
end
end ProPGrothendieck.SurfaceActionLimitTower
