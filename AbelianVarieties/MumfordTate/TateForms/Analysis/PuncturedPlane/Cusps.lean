import AbelianVarieties.MumfordTate.TateForms.Analysis.PuncturedPlane.FramesJetOperators
import AbelianVarieties.MumfordTate.TateForms.Analysis.RiemannSurfaces.CuspedSurface
import AbelianVarieties.MumfordTate.TateForms.Topology.UniversalCover.Sheets

open Matrix Topology Filter Complex Metric Polynomial
open scoped Kronecker
noncomputable section
namespace MumfordTateTateForms.Q
open MumfordTateTateForms.V (UniversalCover₂)
variable {S : Finset ℂ} {x : Pl S} {K : IntermediateField ℚ ℂ} {n : ℕ} {Δ : Cusped K n} {F : Type} [Fintype F] [DecidableEq F]

def HolomorphicAtOnCover (f : UniversalCover₂ x → ℂ) (y : UniversalCover₂ x) : Prop := ∃ g : ℂ → ℂ, AnalyticAt ℂ g y.1.1 ∧ ∀ᶠ y' in 𝓝 y, f y' = g y'.1.1
namespace Frame
variable (Fr : Frame Δ F)
def tA : Matrix F F (PowerSeries ℂ) := .of fun a b => tay fun y => Fr.A y a b
end Frame
end MumfordTateTateForms.Q
