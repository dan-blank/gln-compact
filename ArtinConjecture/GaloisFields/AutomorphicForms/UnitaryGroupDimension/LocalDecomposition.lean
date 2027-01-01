import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.Statement
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.WeightsExist
import ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupDimension.FixedVectorFactorization
set_option autoImplicit false
open scoped Classical
open NumberField
open AutomorphicComparison (Rp)
noncomputable section
namespace ArtinGaloisProofs.UnitaryFormDimension
open DefiniteUnitaryGroup UnitaryBaseChange.UnitaryDescentAscent
open UnitaryBaseChange.InertHeckeOperators (IsLocalProductDecomposition)

section glob
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AutomorphyLiftingStatement.AdConj k} {S : Finset (AutomorphyLiftingStatement.Pl k)} {F : Frame N B C S}

def io (H : FrameFacts F) (w : AutomorphyLiftingStatement.Pl k) (hw : AutomorphyLiftingStatement.conjPlace k w ≠ w) : (LocalAlgebraAt B w)ˣ →* FiniteAdelicUnitaryGroup₄ B C := (H.iota w hw).choose

def Cov (p u : AutomorphyLiftingStatement.Pl k) : Prop := u = p ∨ u = AutomorphyLiftingStatement.conjPlace k p

def Sup (p : AutomorphyLiftingStatement.Pl k) (f : FiniteAdelicUnitaryGroup₄ B C → FiniteAdelicUnitaryGroup₄ B C) : Prop :=
  ∀ g u, prG C u (f g) = if Cov p u then prG C u g else 1

variable (act : AutomorphyLiftingStatement.Pl k → Prop) (rep : AutomorphyLiftingStatement.Pl k → AutomorphyLiftingStatement.Pl k) (E : AutomorphyLiftingStatement.Pl k → FiniteAdelicUnitaryGroup₄ B C → FiniteAdelicUnitaryGroup₄ B C)

structure IsPlaceDecomposition : Prop where
  r1 : ∀ u, act (rep u) ∧ Cov (rep u) u
  r2 : ∀ p u, act p → Cov p u → p = rep u
  sup : ∀ p, act p → Sup p (E p)
  one : ∀ p, ¬ act p → ∀ g, E p g = 1

variable {act rep E}

theorem IsPlaceDecomposition.ec (P : IsPlaceDecomposition act rep E) (H : FrameFacts F) :
    ∀ p q, p ≠ q → ∀ g g', Commute (E p g) (E q g') := fun p q ne g g' => by
  by_cases ap : act p
  · by_cases aq : act q
    · refine H.comm fun u => ?_
      by_cases hp : Cov p u
      · have hq : ¬ Cov q u := fun hq => ne ((P.r2 p u ap hp).trans (P.r2 q u aq hq).symm)
        right; rw [P.sup q aq g' u, if_neg hq]
      · left; rw [P.sup p ap g u, if_neg hp]
    · rw [P.one q aq]; exact Commute.one_right _
  · rw [P.one p ap]; exact Commute.one_left _

end glob
end ArtinGaloisProofs.UnitaryFormDimension
