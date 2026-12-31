import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLTower.GeometricSubgroup
import AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.Clauses
import AnabelianGeometry.Foundations.Statements.KummerTheory.DegreeZeroDivisors

noncomputable section

namespace PadicSections
namespace G
namespace ProLTower

open B HR AffineCurveCorrespondences FermatCoverSystems

section
variable (p l : ℕ) [Fact p.Prime]
def IsTowerLevel₂ (Y : AffineCurveCorrespondences.Cv (K0 p)) (E : IntermediateField (K0 p) (Ω0 p)) : Prop :=
  FiniteDimensional (K0 p) E ∧ E.fixingSubgroup ≤ Y.G ∧ AffineCurveCorrespondences.GeometricProLKernelSet p l Y ⊆ (E.fixingSubgroup : Set (G0 p))
def IsHyperbolicTower (Y : AffineCurveCorrespondences.Cv (K0 p)) : Prop :=
  FiniteDimensional (K0 p) Y.F ∧ Y.S.Finite ∧ ∃ E : IntermediateField (K0 p) (Ω0 p), IsTowerLevel₂ p l Y E ∧ G3l p l E
def Bd (Y : AffineCurveCorrespondences.Cv (K0 p)) (w : ValuationSubring (Ω0 p)) : Prop := w ≠ ⊤ ∧ ¬ AffineCurveCorrespondences.Gd Y.F Y.S w
def Grl (r : ℕ) (E : IntermediateField (K0 p) (Ω0 p)) : Prop := ∃ χ : G0 p → Fin r → ZMod l, ContinuousOn χ {g : G0 p | g ∈ E.fixingSubgroup ∧ Ge p g} ∧
  (∀ g ∈ {g : G0 p | g ∈ E.fixingSubgroup ∧ Ge p g}, ∀ g' ∈ {g : G0 p | g ∈ E.fixingSubgroup ∧ Ge p g}, χ (g * g') = χ g + χ g') ∧
  (∀ g ∈ AffineCurveCorrespondences.GeometricProLKernelSet p l (⟨E, ∅⟩ : AffineCurveCorrespondences.Cv (K0 p)), χ g = 0) ∧ Set.SurjOn χ {g : G0 p | g ∈ E.fixingSubgroup ∧ Ge p g} Set.univ
end

def C0 : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime], l ≠ p → ∀ Y Z : AffineCurveCorrespondences.Cv (K0 p), FiniteDimensional (K0 p) Y.F → IsTowerLevel₂ p l Y Z.F →
  (∀ w : ValuationSubring (Ω0 p), AffineCurveCorrespondences.Gd Y.F Y.S w → AffineCurveCorrespondences.Gd Z.F Z.S w) → AffineCurveCorrespondences.GeometricProLKernelSet p l Y ⊆ AffineCurveCorrespondences.GeometricProLKernelSet p l Z
def C1 : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime], l ≠ p → ∀ E₀ : IntermediateField (K0 p) (Ω0 p), FiniteDimensional (K0 p) E₀ → G3l p l E₀ →
  ∀ r : ℕ, ∃ i : ℕ, ∀ E : IntermediateField (K0 p) (Ω0 p), FiniteDimensional (K0 p) E → Γs p E ≤ Γs p E₀ →
    G3l p l E ∧ (i ≤ (Γs p E).relIndex (Γs p E₀) → Grl p l r E)
def C2 : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime], l ≠ p → ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [CharP K p] [Algebra ka K], B.IsFunField ka K →
  ∀ (Y : AffineCurveCorrespondences.Cv (K0 p)) (C : Subgroup (HE.GK K × G0 p)), IsHyperbolicTower p l Y → Opc p K (AffineCurveCorrespondences.GeometricProLKernelSet p l Y) C → (∀ q ∈ C, q.2 ∈ Y.G) →
  ¬ MarkedLineTower₂.Opb p K (AffineCurveCorrespondences.GeometricProLKernelSet p l Y) C → ∀ E₀ : IntermediateField (K0 p) (Ω0 p), IsTowerLevel₂ p l Y E₀ → G3l p l E₀ →
    ∀ q ∈ C, PuncturedLineSections.Geo p q.1 → q.2 ∈ E₀.fixingSubgroup → q.2 ∈ AffineCurveCorrespondences.GeometricProLKernelSet p l (⟨E₀, ∅⟩ : AffineCurveCorrespondences.Cv (K0 p))
end ProLTower
end G
end PadicSections
