import AnabelianGeometry.Foundations.Statements.SectionsOfLine.LineMinusPoints
import AnabelianGeometry.Foundations.Statements.GraphsOfMaps.Basic

namespace PadicSections
namespace G
namespace SectionCollineations

open AffineCurveCorrespondences LineMinusPoints

noncomputable section

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]
abbrev CurveWithAllPlacesRemoved (F : IntermediateField K (HE.Cl K)) : Cv K := ⟨F, Set.univ⟩
def IsInTowerOverField (L : IntermediateField K (HE.Cl K)) (t : HE.Cl K) : Prop := ∀ g ∈ GeometricProLKernelSet p l (CurveWithAllPlacesRemoved L), g t = t
def KummerClassPullsBack (C : Subgroup (HE.GK K × HE.GK K)) (u u' : HE.Cl K) (κ : ℤ_[l]) : Prop := ∃ U : Subgroup (HE.GK K), IsOpen (U : Set (HE.GK K)) ∧ (∀ q ∈ C, q.1 ∈ U → q.1 u' = u' ∧ q.2 u = u) ∧
  KummerCharactersAgreeLAdicPower p l (C ⊓ U.prod ⊤) u u' κ
def ForallFieldCorrespondence (P : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (_ : IntermediateField K (HE.Cl K)) (_ : Subgroup (HE.GK K × HE.GK K)), Prop) : Prop :=
  ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (F L : IntermediateField K (HE.Cl K)) (C : Subgroup (HE.GK K × HE.GK K)) (x : HE.Cl K), FiniteDimensional K F → FiniteDimensional K L →
    (⊥ : IntermediateField K (HE.Cl K)).toSubfield = SubfieldWithFiniteConstants p {x} 1 → Cor p l (CurveWithAllPlacesRemoved F) (CurveWithAllPlacesRemoved L) C → P p l K L C
def IsLinePullbackWithConstantBijection (C : Subgroup (HE.GK K × HE.GK K)) (y f : HE.Cl K) (κ : ℤ_[l]) : Prop := f ∉ HE.kSet (K := K) p ∧ InP p l κ ∧ ∃ c : HE.Cl K → HE.Cl K, c 0 = 0 ∧ c 1 = 1 ∧
  Set.BijOn c (HE.kSet (K := K) p) (HE.kSet (K := K) p) ∧ ∀ t ∈ HE.kSet (K := K) p, KummerClassPullsBack p l C (y - t) (f - c t) κ
def M1 : Prop := ForallFieldCorrespondence fun p l _ _ K _ _ L C => ∀ y : HE.Cl K, IsInTowerOverField p l L y → y ∉ HE.kSet (K := K) p → ∃ (f : HE.Cl K) (κ : ℤ_[l]), IsLinePullbackWithConstantBijection p l C y f κ
def M2 : Prop := ForallFieldCorrespondence fun p l _ _ K _ _ L C => ∃ κ : ℤ_[l], ∀ y : HE.Cl K, IsInTowerOverField p l L y → y ∉ HE.kSet (K := K) p → ∃ f : HE.Cl K, IsLinePullbackWithConstantBijection p l C y f κ
end

end SectionCollineations
end G
end PadicSections
