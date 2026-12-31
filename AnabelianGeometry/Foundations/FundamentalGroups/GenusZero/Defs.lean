import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.ConstantField
import AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.KernelIsomorphism
import AnabelianGeometry.Foundations.FundamentalGroups.TowerMatching.ConjugateStabilizers
import AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.RootsInTower
import AnabelianGeometry.Foundations.Curves.SmallPoints.Existence
import AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.ThreePointRigidity

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroSpecialisation

open B HR

variable {K : Type} [Field K]

abbrev ClosureResidueField (u : ValuationSubring (HE.Cl K)) : Type := IsLocalRing.ResidueField u

open Classical in
def redPt (u : ValuationSubring (HE.Cl K)) : Option (HE.Cl K) → Option (ClosureResidueField u)
  | none => none
  | some c => if h : c ∈ u then some (IsLocalRing.residue u ⟨c, h⟩) else none

def abar (u : ValuationSubring (HE.Cl K)) {n : ℕ} (a : Fin n → Option (HE.Cl K)) :
    Fin n → Option (ClosureResidueField u) := fun i => redPt u (a i)

def res (u : ValuationSubring (HE.Cl K)) (c : HE.Cl K) (h : c ∈ u) : ClosureResidueField u :=
  IsLocalRing.residue u ⟨c, h⟩

def Good (p l : ℕ) (u : ValuationSubring (HE.Cl K)) {n : ℕ} (a : Fin n → Option (HE.Cl K)) : Prop :=
  u ≠ ⊤ ∧ p.Prime ∧ p ≠ l ∧ CharP (ClosureResidueField u) p ∧ (∀ x : ClosureResidueField u, ∃ m : ℕ, 1 ≤ m ∧ x ^ (p ^ m) = x) ∧
    Function.Injective (abar u a)

open Classical in
def resOr (u : ValuationSubring (HE.Cl K)) (c : HE.Cl K) : ClosureResidueField u :=
  if h : c ∈ u then res u c h else 0

def IsCompatiblePrimitiveRootsOfUnity (l : ℕ) (ze : ℕ → HE.Cl K) : Prop :=
  ∀ b, IsPrimitiveRoot (ze b) (l ^ b) ∧ ze (b + 1) ^ l = ze b

def Over {k' : Type} [Field k'] (l : ℕ) {n : ℕ} (a : Fin n → Option k') (x : Option k')
    (W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS a)) : Prop :=
  twOverSet k' (RatFunc k') {V | OverPt x V} _ W.1

end GenusZeroSpecialisation

open GenusZeroSpecialisation HR

namespace GenusZeroSpecialisation

variable {K : Type} [Field K]

def Fixed {n : ℕ} (a : Fin n → Option (HE.Cl K)) : Prop :=
  ∀ (g : HE.GK K) (i : Fin n), Option.map (⇑g) (a i) = a i

end GenusZeroSpecialisation

end G
end PadicSections
