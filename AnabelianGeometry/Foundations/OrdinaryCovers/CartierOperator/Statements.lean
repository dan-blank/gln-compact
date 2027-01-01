import Mathlib
import AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

def OCaInPlaceL (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∃ (V : HPlace k F) (t : F), IsUnif V t

def OCaInPlace (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → OCaInPlaceL k F

def ValueZPowUniformizerOn (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ (V : HPlace k F) (t : F), IsUnif V t → ∀ h : F, h ≠ 0 → ∃ n : ℤ, V.1.valuation h = V.1.valuation t ^ n

def ValueZPowUniformizer (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → ValueZPowUniformizerOn k F

def FrobeniusUniformizerPowersSpanOn (q : ℕ) (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ (V : HPlace k F) (t : F), IsUnif V t → ∀ h : F, ∃ g : Fin q → F, h = ∑ j : Fin q, g j ^ q * t ^ (j : ℕ)

def FrobeniusUniformizerPowersSpan (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → FrobeniusUniformizerPowersSpanOn q k F

def InfiniteOrderEqZeroOn (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ (V : HPlace k F) (t : F), IsUnif V t → ∀ h : F, (∀ n : ℕ, V.1.valuation h ≤ V.1.valuation t ^ n) → h = 0

def InfiniteOrderEqZero (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → InfiniteOrderEqZeroOn k F

def FrobeniusTermOrderGeOn (q : ℕ) (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ (V : HPlace k F) (t : F), IsUnif V t → ∀ (g : Fin q → F) (n : ℤ), V.1.valuation (∑ j : Fin q, g j ^ q * t ^ (j : ℕ)) ≤ V.1.valuation t ^ n →
    ∀ j : Fin q, V.1.valuation (g j ^ q * t ^ (j : ℕ)) ≤ V.1.valuation t ^ n

def FrobeniusTermOrderGe (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → FrobeniusTermOrderGeOn q k F

def FrobeniusCoeffUniqueOn (q : ℕ) (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ (V : HPlace k F) (t : F), IsUnif V t → ∀ g g' : Fin q → F,
    ∑ j : Fin q, g j ^ q * t ^ (j : ℕ) = ∑ j : Fin q, g' j ^ q * t ^ (j : ℕ) → g = g'

def FrobeniusCoeffUnique (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → FrobeniusCoeffUniqueOn q k F

def FormsSpannedByDUniformizerOn (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ (V : HPlace k F) (t : F), IsUnif V t → ∀ ω : KaehlerDifferential k F, ∃ h : F, ω = h • dd (k := k) t

def FormsSpannedByDUniformizer (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → FormsSpannedByDUniformizerOn k F

def DUniformizerNeZeroOn (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ (V : HPlace k F) (t : F), IsUnif V t → dd (k := k) t ≠ 0

def DUniformizerNeZero (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → DUniformizerNeZeroOn k F

def CartierTopCoeffFormulaOn (q : ℕ) (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ C : KaehlerDifferential k F →+ KaehlerDifferential k F, IsCartier q C → ∀ (t : F) (g : Fin q → F) (j : Fin q), (j : ℕ) = q - 1 →
    C ((∑ i : Fin q, g i ^ q * t ^ (i : ℕ)) • dd (k := k) t) = g j • dd (k := k) t

def CartierTopCoeffFormula (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → CartierTopCoeffFormulaOn q k F

def DerivIntegralOfIntegralOn (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ (V : HPlace k F) (t : F), IsUnif V t → ∀ h : F, V.1.valuation h ≤ 1 →
    ∃ h' : F, dd (k := k) h = h' • dd (k := k) t ∧ V.1.valuation h' ≤ 1

def DerivIntegralOfIntegral (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → DerivIntegralOfIntegralOn k F

def FormEqZeroOfCoeffsOn (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ (V : HPlace k F) (t : F), IsUnif V t → ∀ (ω : KaehlerDifferential k F) (a : ℕ → k), IsFormSer V t ω a → (∀ i, a i = 0) → ω = 0

def FormEqZeroOfCoeffs (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → FormEqZeroOfCoeffsOn k F

def CartierFixesDlogOn (q : ℕ) (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ C : KaehlerDifferential k F →+ KaehlerDifferential k F, IsCartier q C → ∀ f : F, f ≠ 0 → C (dlog (k := k) f) = dlog (k := k) f

def CartierFixesDlog (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → CartierFixesDlogOn q k F

def DlogProdZPowOn (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ (s : ℕ) (f : Fin s → F) (n : Fin s → ℤ), (∀ i, f i ≠ 0) →
    dlog (k := k) (∏ i, f i ^ n i) = ∑ i, n i • dlog (k := k) (f i)

def DlogProdZPow (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → DlogProdZPowOn k F

end Z
end PadicSections
