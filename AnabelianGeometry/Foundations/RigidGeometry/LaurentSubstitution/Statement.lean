import Mathlib
import AnabelianGeometry.Foundations.Statements.CurveModels.OrthogonalDecomposition
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
section O6SbD
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K)
def IsCoeffwiseContinuous (ψ : K → K) : Prop := ∀ (x : ℕ → K) (y : K) (M : ℝ), (∀ k, ‖x k‖ ≤ M) →
  (∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ k j n, n ≤ -(N : ℤ) → ‖L.co (x k) j n‖ ≤ ε) →
  (∀ j n, Tendsto (fun k => L.co (x k) j n) atTop (𝓝 (L.co y j n))) →
  (∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ k j n, n ≤ -(N : ℤ) → ‖L.co (ψ (x k)) j n‖ ≤ ε) ∧
    ∀ j n, Tendsto (fun k => L.co (ψ (x k)) j n) atTop (𝓝 (L.co (ψ y) j n))
def DiscMonomial (j : Fin (r + 1)) (n : ℤ) : K := L.of (Pi.single j (Pi.single n 1))
end O6SbD
end PadicSections.G.LocalCurveModels
