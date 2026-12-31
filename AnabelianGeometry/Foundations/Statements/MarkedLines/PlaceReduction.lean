import AnabelianGeometry.Foundations.Statements.MarkedLines.LiftWithoutPlace
import AnabelianGeometry.Foundations.Statements.MarkedLines.Main
import AnabelianGeometry.Foundations.Heights.FunctionFields.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import AnabelianGeometry.Foundations.Statements.SectionsOfLine.EqualClasses
import AnabelianGeometry.Foundations.Statements.FermatCovers.Part02
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import AnabelianGeometry.Foundations.Statements.MarkedExtensions.Basic

namespace PadicSections
namespace G
namespace MarkedLineValuations

open B HR AffineCurveCorrespondences PuncturedLineSections Sa Classical

noncomputable section

section
variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (X : Cv K)
abbrev AdjoinOverConstants (T : Set (HE.Cl K)) : IntermediateField (kF (K := K) p) (HE.Cl K) := IntermediateField.adjoin _ (T ∪ (X.F : Set (HE.Cl K)))
def hq (x : HE.Cl K) : ℚ := (ht (kF (K := K) p) (⟨x, IntermediateField.subset_adjoin _ _ (Or.inl rfl)⟩ : AdjoinOverConstants p X {x}) : ℚ) / ((AdjoinOverConstants p X ∅).relfinrank (AdjoinOverConstants p X {x}) : ℚ)
end
def HeightGaloisInvariance : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ X : Cv K, FiniteDimensional K X.F → (∀ g ∈ X.G, ∀ x, hq p X (g x) = hq p X x) ∧ ∀ E : IntermediateField (kF (K := K) p) (HE.Cl K), AdjoinOverConstants p X ∅ ≤ E → (AdjoinOverConstants p X ∅).relfinrank E ≠ 0 →
  IsFunField (kF (K := K) p) E ∧ ∀ x : E, (ht (kF (K := K) p) x : ℚ) = hq p X x * (AdjoinOverConstants p X ∅).relfinrank E
def Cmp : Prop := ForallMarkedLine fun p _ K _ _ A L => L.IsAdmissibleLine p → ∀ (x x' : HE.Cl K) (j : ℕ), L.IsProperPoint x → L.IsProperPoint x' → IsSeparable A.X.F (x ^ p ^ j) → IsSeparable A.X.F (x' ^ p ^ j) → (p : ℚ) ^ j * (hq p A.X x + hq p A.X x') < 1 → x = x'
end

end MarkedLineValuations
end G
end PadicSections
