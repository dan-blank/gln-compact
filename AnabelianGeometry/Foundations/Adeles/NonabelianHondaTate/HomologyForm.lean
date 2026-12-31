import AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement
import AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyConditions
import AnabelianGeometry.Foundations.Adeles.NonabelianHondaTate.IdelicStatements
import AnabelianGeometry.Foundations.Adeles.NonabelianHondaTate.GroupData

namespace PadicSections
namespace G

open Classical

section EpsilonCondition

variable {F Om Pl : Type} {R : Pl → Type} [Field F] [Fintype F] [Field Om]
  [∀ y, Field (R y)] [∀ y, Fintype (R y)] [∀ y, Algebra F (R y)]

def EpsilonCondition (A : IdeleCharacterData F Om Pl R) (g : ℕ) : Prop :=
  ∀ ch ∈ A.CC, ¬ IsTrivialInDegreeZero (F := F) ch → ∀ T, IsIdeleCharConductor ch T → ∃ de : ℤ,
    effectiveDivisorCharSum₂ (F := F) ch T de ≠ 0 ∧ (∀ i : ℤ, de < i → effectiveDivisorCharSum₂ (F := F) ch T i = 0) ∧
    (effectiveDivisorCharSum₂ (F := F) ch T de * (constantFieldCard (F := F) : Om) / ((constantFieldCard (F := F) : Om) ^ g * localGaussSumProduct A.ps ch T)) ≠ 0 ∧
    IsIntegral ℤ (effectiveDivisorCharSum₂ (F := F) ch T de * (constantFieldCard (F := F) : Om) /
      ((constantFieldCard (F := F) : Om) ^ g * localGaussSumProduct A.ps ch T)) ∧
    IsIntegral ℤ (effectiveDivisorCharSum₂ (F := F) ch T de * (constantFieldCard (F := F) : Om) /
      ((constantFieldCard (F := F) : Om) ^ g * localGaussSumProduct A.ps ch T))⁻¹

end EpsilonCondition

end G
end PadicSections
