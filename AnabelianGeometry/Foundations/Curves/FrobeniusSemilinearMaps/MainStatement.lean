import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.SourceModel
import AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.WordsAndOperators

noncomputable section

namespace PadicSections
namespace G
namespace InverseFrobeniusLinearOrders

open Polynomial

def FrobeniusDecompositionSetting (p : ℕ) [Fact p.Prime] [NeZero p] (k0 Kt : Type) [Field k0] [Finite k0] [CharP k0 p] [Field Kt]
    [Algebra k0 Kt] (y : Kt) (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (n : ℕ) (w w' : Kt) (Si Fs : Finset k0)
    (ga : ℤ) (om : KummerReductionSourceData.TeichmullerMapData k0 p) (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (Dp : PsiSemilinearData.Dat Kt p) : Prop :=
  FrobeniusSemilinearHypotheses p k0 Kt y C K1 n w w' Si Fs ga om ∧ AddL.IsFrobeniusDecompositionBy D y ∧ AddL.IsFrobeniusDecompositionBy Dp y

def OrderAtLeast₃ {F : Type} [Field F] (v : ValuationSubring F) (x : F) (m : ℤ) : Prop :=
  ∀ t, OrdOne v t → v.valuation x ≤ v.valuation t ^ m

def OrdEq {F : Type} [Field F] (v : ValuationSubring F) (x : F) (m : ℤ) : Prop :=
  ∀ t, OrdOne v t → v.valuation x = v.valuation t ^ m

def Loc : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (K' : Type) [Field K'] [CharP K' p] (Dq : PsiSemilinearData.Dat K' p),
    (∀ x, Dq.si x = x ^ p) → ∀ (v : ValuationSubring K') (t : K'), OrdOne v t →
    (∀ x : K', x ≠ 0 → ∃ j : ℤ, v.valuation x = v.valuation t ^ j) →
    Finite (IsLocalRing.ResidueField v) → ∀ ps' : K' →+ K', (∀ a b, ps' (a ^ p * b) = a * ps' b) →
    ps' ≠ 0 → ∃ ka : ℤ, ∀ j : ℤ, ps' '' {x | OrderAtLeast₃ v x j} = {x | OrderAtLeast₃ v x ⌈((j + ka : ℤ) : ℚ) / p⌉}

end InverseFrobeniusLinearOrders
end G
end PadicSections
