import Mathlib
import AnabelianGeometry.Foundations.Statements.Correspondences.SingleClosure
import AnabelianGeometry.Foundations.FundamentalGroups.MarkedLines.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.MarkedLines.OpenGraph
import AnabelianGeometry.Foundations.Statements.FermatCovers.Part02
import AnabelianGeometry.Foundations.Statements.MarkedExtensions.Basic

noncomputable section

namespace PadicSections
namespace G
namespace ProLTower

open B HR AffineCurveCorrespondences FermatCoverSystems

def G3l (p l : ℕ) [Fact p.Prime] (E : IntermediateField (K0 p) (Ω0 p)) : Prop := ∃ χ : G0 p → Fin 3 → ZMod l, ContinuousOn χ {g : G0 p | g ∈ E.fixingSubgroup ∧ Ge p g} ∧
  (∀ g ∈ {g : G0 p | g ∈ E.fixingSubgroup ∧ Ge p g}, ∀ g' ∈ {g : G0 p | g ∈ E.fixingSubgroup ∧ Ge p g}, χ (g * g') = χ g + χ g') ∧ (∀ g ∈ GeometricProLKernelSet p l (⟨E, ∅⟩ : Cv (K0 p)), χ g = 0) ∧ Set.SurjOn χ {g : G0 p | g ∈ E.fixingSubgroup ∧ Ge p g} Set.univ
def Opc (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (Z : Set (G0 p)) (C : Subgroup (HE.GK K × G0 p)) : Prop := IsClosed (C : Set (HE.GK K × G0 p)) ∧
  IsOpen {g : HE.GK K | ∃ g', (g, g') ∈ C} ∧
  (∀ q ∈ C, ∀ m n : ℕ, 1 ≤ m → (∀ c : HE.Cl K, c ^ p ^ m = c → q.1 c = c ^ p ^ n) → ∀ c : Ω0 p, c ^ p ^ m = c → q.2 c = c ^ p ^ n) ∧
  ∀ g', ((1 : HE.GK K), g') ∈ C ↔ g' ∈ Z
end ProLTower
end G
end PadicSections
