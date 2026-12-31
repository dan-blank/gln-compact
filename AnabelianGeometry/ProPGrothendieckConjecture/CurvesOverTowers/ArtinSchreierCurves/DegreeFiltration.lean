import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.ArtinSchreierCurves.Defs
import ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.N
open Polynomial Module
open scoped Classical
section
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] (w : V → ℕ) (M : ℕ → Submodule k V)
def IsDegreeFiltration : Prop := (∀ g n, g ∈ M n ↔ g = 0 ∨ w g < n) ∧ ∀ g ≠ 0, ∀ h ∈ M (w g + 1), ∃ c : k, h - c • g ∈ M (w g)
variable {w M} (f : IsDegreeFiltration w M) (I : Submodule k V)
include f
end
variable {p : ℕ} [hp : Fact p.Prime] {κ : ArtinSchreierExponent₂ p}
end ProPGrothendieck.CurvesOverTowers.N
