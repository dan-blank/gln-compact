import GaussianModel.FormsAsCovers.ShtukaGraph.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.AlgebraMap
import GaussianModel.FormsAsCovers.ShtukaGraph.Bands.DensityTimes
import GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.Defs
import GaussianModel.AllRanks.Limit.StandingHypotheses

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.Limit Matrix Finset
export FormsAsCovers.Tube (Stays duration position Twice)
export FormsAsCovers.Graph.GraphBandOrders (densityTime)

section
variable {n : ℕ} {P Q : Type} [Divisors P]

structure IsChains (c : P → Chain n) : Prop where
  unit (φ : Test (Fin n) ℝ) : (fun p => (c p).G φ) ∈ units P
  bound : ∃ k C, ∀ (φ : Test (Fin n) ℝ) p, |(c p).G φ| ≤ C * φ.gauge k * majorant p

def window (c : Chain n) (i : Fin n) : ℝ := duration c + FormsAsCovers.Tube.age c (Pi.single i 1) + FormsAsCovers.Tube.age c.mirror (Pi.single i 1)

def Obeys (c : Chain n) (τ : ℝ → ℝ) : Prop := ∀ g : GL (Fin n) 𝔸, Stays (g⁻¹ • c) → Twice (τ (position g)) (window (g⁻¹ • c))

variable (n) in
def stretch (t : ℝ) : GL (Fin n) ℝ := GeneralLinearGroup.scalar (Fin n) (.mk0 (Real.exp (t / n)) (Real.exp_ne_zero _))

variable (n) in
def dilation (t : ℝ) : GL (Fin n) 𝔸 := Chain.join (stretch n t) 1

variable (n) in
abbrev ratField [NeZero n] : HasField n := ⟨ℚ, n, NeZero.pos n, by simp⟩

variable [Limit.Places n Q]

end

variable {I P : Type} {n : I → ℕ}

end GaussianTensorProducts
