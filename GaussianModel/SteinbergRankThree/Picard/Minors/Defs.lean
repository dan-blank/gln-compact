import GaussianModel.SteinbergRankThree.Picard.Nets.Graphs
import GaussianModel.SteinbergRankThree.PadicHalfSpace.BuildingVertices

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Lam MvPolynomial MeasureTheory Topology
open Bundles (IsUnitFn)
open scoped NNReal

variable [Datum] (ι : Type) [Fintype ι]

abbrev Lines : Type := admissible ι

abbrev Poly : Type := MvPolynomial (Lines ι) ℝ

structure Piece where
  Z : Set (ι → G)
  v : ι → Vertex
  measurable : MeasurableSet Z
  bounded : IsCompact (closure Z)

variable {ι}

def Positive (μ : Lines ι) : Prop := ∀ g z, 0 < μ.1.ω g z

def Under (μ ν : Lines ι) : Prop := ∃ a b, Positive a ∧ Positive b ∧ (μ + a).1.Below (ν + b).1

inductive Piece.Relation (p : Piece ι) : Poly ι → Prop
  | add (μ ν : Lines ι) : Relation p (X (μ + ν) - X μ - X ν)
  | apart {n : ℕ} (μ ν : Fin n → Lines ι) (f : Fin n → (ι → Hs) → Cl) : (∀ i, IsFn ⊥ (f i)) → (∀ i, Positive (ν i) ∨ f i = 1 ∧ Under (ν i) (μ i)) →
    (∀ g ∈ p.Z, ∀ z, (∀ i, 0 < (p.v i).hat (z i)) →
      (∀ i, ‖f i z‖₊ * (ν i).1.ω g z ≤ (μ i).1.ω g z) ∧ ∃ i, ‖f i z‖₊ * (ν i).1.ω g z = (μ i).1.ω g z) → Relation p (∏ i, (X (μ i) - X (ν i)))

def Piece.ideal (p : Piece ι) : Ideal (Poly ι) := .span {x | p.Relation x}

end SteinbergRankThree.Picard.Minors
