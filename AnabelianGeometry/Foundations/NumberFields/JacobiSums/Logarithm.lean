import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace BrumerPadicLogarithms

open NumberField Filter

def ForCompleteUltrametricFields (X : ∀ (p : ℕ) (Ω : Type) [NontriviallyNormedField Ω], Prop) : Prop := ∀ (p : ℕ) (Ω : Type) [NontriviallyNormedField Ω] [CompleteSpace Ω] [IsUltrametricDist Ω] [CharZero Ω], p.Prime → ‖(p : Ω)‖ = (p : ℝ)⁻¹ → X p Ω
def IsPadicLogLimit (p : ℕ) {Ω : Type} [NontriviallyNormedField Ω] (u x : Ω) : Prop := Tendsto (fun k : ℕ => (u ^ p ^ k - 1) / (p : Ω) ^ k) atTop (nhds x)
end BrumerPadicLogarithms
end G
end PadicSections
