import GaussianModel.FiniteCovers.Algebraicity.Packing.DitheredCells
import GaussianModel.FiniteCovers.Algebraicity.Noise.TwistsTranslates
open scoped FiniteCoverTheory.Flags

namespace FiniteCoverTheory.DivisibilityMarkings
open Shtuka₂ FiniteCoverTheory.Flags Filter Packing

inductive IsPositiveClassicalCombination (S : System) {A : Type} [AddCommGroup A] (r : ℕ) : ℝ → S.Flag A → Prop
  | cell {a q} : 0 ≤ a → IsCell q r → IsPositiveClassicalCombination S r a ((a : ℝ) • (S.read q + S.whole A (-1)))
  | add {a b y z} : IsPositiveClassicalCombination S r a y → IsPositiveClassicalCombination S r b z → IsPositiveClassicalCombination S r (a + b) (y + z : GaussianFoundations.Flag _)

def Marks.IsClassical {I : Index} {G : Type} {W : Ground G} {A : FinAb I} (C : Marks W A) : Prop :=
  ∃ r : I → ℕ, (I.Tame fun i => r i) ∧ ∀ᶠ i in I.𝒰, ∀ v, IsPositiveClassicalCombination W.toSystem (r i) (C.weight.val i v) (C.flag i v)

end FiniteCoverTheory.DivisibilityMarkings
