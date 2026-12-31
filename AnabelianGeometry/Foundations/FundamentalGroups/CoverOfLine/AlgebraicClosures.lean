import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.CoverOfLine.GaloisFixedField
import AnabelianGeometry.Foundations.Statements.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open B HR

variable {k k1 : Type} [Field k] [Field k1]

theorem transcendental_of_mem_closure_constants_union [IsAlgClosed k] (l : ℕ) {n : ℕ} (b : Fin n → Option k) (z : MarkedLineTower l b)
    (ht : tM l b ∈ Subfield.closure (Set.range (cM l b) ∪ {z})) : isTranscendentalVia (towerConstantsHom l b) z :=
  isTranscendentalVia_of (towerConstantsHom l b) z (tM l b) (by rwa [towerConstantsHom_range]) (param_not_mem_range_constantsHom l b)

theorem lineCoverFixingSubgroup_sub (l : ℕ) {n : ℕ} (b : Fin n → Option k) (z : MarkedLineTower l b)
    (ht : tM l b ∈ Subfield.closure (Set.range (cM l b) ∪ {z})) :
    (IntermediateField.fixedField (lineCoverFixingSubgroup l b z)).toSubfield =
      Subfield.closure (Set.range (towerConstantsHom l b) ∪ {z}) := by
  rw [lineCoverFixingSubgroup_fixed]; exact lineCoverField_sub l b z ht

def ratFuncEquivFixedField [IsAlgClosed k] (l : ℕ) {n : ℕ} (b : Fin n → Option k) (th : k1 ≃+* k) (z : MarkedLineTower l b)
    (ht : tM l b ∈ Subfield.closure (Set.range (cM l b) ∪ {z})) :
    RatFunc k1 ≃+* towerLayerField (lineCoverFixingSubgroup l b z) :=
  ratFuncEquivGeneratedSubfield (towerConstantsHom l b) th z (transcendental_of_mem_closure_constants_union l b z ht) _ (lineCoverFixingSubgroup_sub l b z ht)

variable [IsAlgClosed k] (l : ℕ) {n : ℕ} (b : Fin n → Option k) (th : k1 ≃+* k) (z : MarkedLineTower l b)
    (ht : tM l b ∈ Subfield.closure (Set.range (cM l b) ∪ {z}))

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
