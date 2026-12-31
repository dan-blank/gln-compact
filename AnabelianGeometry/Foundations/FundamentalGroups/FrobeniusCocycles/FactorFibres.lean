import Mathlib
import AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.FunctionalEquation
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.LinearSystemBaseChange

noncomputable section

namespace PadicSections.G.Kal

open Matrix TensorProduct Polynomial Module Kronecker

variable {l : ℕ} [Fact l.Prime] {g : ℕ}
variable {G G₀ : Type} [Group G] [TopologicalSpace G] [Group G₀] [TopologicalSpace G₀] {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev BoundedTorsionFunctionField (l : ℕ) [Fact l.Prime] (ι : Type) : Type := FractionRing (BoundedTorsionFunctionAlgebra l (ι → ℤ_[l]))
abbrev I0 {g : ℕ} (i₀ : Fin g) : Type := {j : J g // j.1 ≠ i₀}
def up {k : Type} [Field k] {g : ℕ} (i₀ : Fin g) (d : J g → k) : Matrix (J g) (I0 i₀) k := fun i j => if i = (i₀, false) then -d j.1 / d i else if i = j.1 then 1 else 0
def Red (s : Tor l (ι → ℤ_[l])) (x : (BoundedTorsionFunctionField l ι)) (y : Kb l) : Prop := ∃ a b : BoundedTorsionFunctionAlgebra l (ι → ℤ_[l]), b.1 s ≠ 0 ∧ x * algebraMap _ _ b = algebraMap _ _ a ∧ y * b.1 s = a.1 s
end PadicSections.G.Kal
