import GaussianModel.QuaternionForms.Position.Algebra.TwoVariableElements
import GaussianModel.QuaternionForms.Position.QuotientsAndSubgroups.Quotient

noncomputable section
namespace QuaternionForms
open Set Function Filter Topology MeasureTheory Quaternion

variable {F F' D D' B R R' : Type} [VField F] [VComplete F] [VField F'] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D'] [NRing B] [NRing R] [NRing R'] {d : Const F →ᵣ R} {S : Scaling F D} {Δ : Disc S} {Z : Shape D}

local instance Position.hasConst_int {E : Type} [VField E] : HasConst (𝒪 E) := ⟨_, _, _, VField.serves E⟩

namespace Position
variable {V : Vars (𝒪.ofConst F) d (Unit ⊕ Unit)} {χ : ℝ → ℝ} {f : S3 → ℝ}

variable (Δ Z V) in
abbrev Second (p : Pt R) (a : ℍ) : Prop := Δ.PlacesAt Z (fun b : Bool => cond b (V.var (.inr ())) (V.old (.id F))) p (cond · a 1)

variable (Δ Z V χ) in
def Reads (g : Pt R → ℝ) (f : S3 → ℝ) : Prop := ∀ p u, ∀ τ ∈ tsupport χ, Second Δ Z V p (place τ u) → g p = f u

end Position

end QuaternionForms
