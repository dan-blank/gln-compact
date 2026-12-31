import GaussianModel.FormsAsCovers.Boundary.LowerBound.TriangularDivisor
import GaussianModel.FormsAsCovers.SheafTests.Tubes.Main
import GaussianModel.AllRanks.TestFunctions.LocalComponents

noncomputable section
namespace FormsAsCovers.Boundary.Lower
open Grand Grand.𝔸 Grand.Chain Grand.Chain.Blocks MeasureTheory Finset
open Tube (Stays duration)
open scoped Matrix
variable {n k : ℕ} {c : Chain n} {s a b ρ : ℝ} {x : Fin n → 𝔸} {t : Fin n → Fin n → 𝔸} {y w : 𝔸} {q : ℚ}

def odd : AddSubgroup 𝔸 := (⊥ : AddSubgroup ℝ).prod (⨅ m : ℤ, multiples (2 ^ m))

def Holds (c : Chain n) (s : ℝ) (v : Fin n → 𝔸) : Prop := ∃ x ∈ c.fwd.stab s, ∀ i, x i - v i ∈ odd

def idem : 𝔸 := (1, single 2 1)

def frame (t : Fin n → Fin n → 𝔸) : Matrix (Fin n) (Fin n) 𝔸 := idem • (Matrix.of t)ᵀ + (1 - idem) • 1

end FormsAsCovers.Boundary.Lower
