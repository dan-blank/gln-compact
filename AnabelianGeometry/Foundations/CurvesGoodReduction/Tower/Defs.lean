import Mathlib
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.Defs
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.UnramifiedLimit

noncomputable section

namespace PadicSections
namespace V

variable (L FL F E : Type) [Field L] [Field FL] [Field F] [Field E] [Algebra L FL]
  [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E]

structure TowHyp : Prop where
  funField : B.IsFunField L FL
  agree : ∀ c : L, algebraMap FL F (algebraMap L FL c) =
    algebraMap (AlgebraicClosure L) F (algebraMap L (AlgebraicClosure L) c)
  gen : IntermediateField.adjoin (AlgebraicClosure L) (Set.range (algebraMap FL F)) = ⊤
  disj : ∀ (n : ℕ) (a : Fin n → FL), LinearIndependent L a →
    LinearIndependent (AlgebraicClosure L) (fun i => algebraMap FL F (a i))
  closedE : IsAlgClosed E
  alg : Algebra.IsAlgebraic F E

abbrev TowerField₂ (p : ℕ) : IntermediateField F E := K.S3M (AlgebraicClosure L) F E p

variable {L FL F E}

end V
end PadicSections
