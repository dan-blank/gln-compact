import AnabelianGeometry.Foundations.Statements.KummerTheory.DegreeZeroDivisors
import AnabelianGeometry.Foundations.Statements.KummerTheory.CommonFrobenius
import AnabelianGeometry.Foundations.Statements.Tripod.Main

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

section
variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p] (X Y : Cv K) (C : Subgroup (HE.GK K × HE.GK K))
def IsGraphOfMapOverConstants : Prop := IsClosed (C : Set (HE.GK K × HE.GK K)) ∧ (∀ g, g ∈ X.G ↔ ∃ g', (g, g') ∈ C) ∧
  (∀ q ∈ C, q.2 ∈ Y.G ∧ ∀ c ∈ HE.kSet (K := K) p, q.1 c = q.2 c) ∧ ∀ g', ((1 : HE.GK K), g') ∈ C ↔ g' ∈ GeometricProLKernelSet p l Y
def KillsInertiaAtGoodPlaces : Prop := ∀ w : ValuationSubring (HE.Cl K), Gd X.F X.S w → ∀ i ∈ X.G, HE.InertAt i w → (i, (1 : HE.GK K)) ∈ C
def Same (w w' : ValuationSubring (HE.Cl K)) : Prop := ∀ z ∈ ConstantFieldCompositum₄ p X, z ∈ w ↔ z ∈ w'
def MapsToCuspWithExponent (w v : ValuationSubring (HE.Cl K)) (α : ℤ_[l]) : Prop := w ≠ ⊤ ∧ v ≠ ⊤ ∧ ¬ Gd Y.F Y.S v ∧ α ≠ 0 ∧ KummerOrderProportional p l X Y C w v α
def Lift (X' Y' : Cv K) (C' : Subgroup (HE.GK K × HE.GK K)) : Prop := FiniteDimensional K X'.F ∧ X.F ≤ X'.F ∧ Y.F ≤ Y'.F ∧ X'.S.Finite ∧
  GeometricProLKernelSet p l Y ⊆ GeometricProLKernelSet p l Y' ∧ IsGraphOfMapOverConstants p l X' Y' C' ∧ KillsInertiaAtGoodPlaces X' C' ∧ ∀ g ∈ X'.G, ∃ g' ∈ Y'.G, (g, g') ∈ C ∧ (g, g') ∈ C'
def Two (m : ℕ) : Prop := ∃ w₁ w₂ v₁ v₂ α₁ α₂, MapsToCuspWithExponent p l X Y C w₁ v₁ α₁ ∧ MapsToCuspWithExponent p l X Y C w₂ v₂ α₂ ∧ ¬ Same p Y v₁ v₂ ∧
  ¬ (l : ℤ_[l]) ^ (m + 1) ∣ α₁ * α₂
end
def H0 (P : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (_ _ : Cv K) (_ : Subgroup (HE.GK K × HE.GK K)) (_ : ℕ), Prop) : Prop :=
  ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X Y : Cv K) C a, FiniteDimensional K X.F → X.S.Finite → Y.IsAdmissibleCurve p a → IsGraphOfMapOverConstants p l X Y C → KillsInertiaAtGoodPlaces X C → P p l K X Y C a
end AffineCurveCorrespondences
end G
end PadicSections
