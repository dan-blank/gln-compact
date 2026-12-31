import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

structure KCurve (Om : Type u) [Field Om] (F : Type u) [Field F] [Algebra Om F] (f : Om[X]) where
  x : F
  y : F
  eq : y ^ 2 = aeval x f
  tr : Transcendental Om x
  gen : IntermediateField.adjoin Om ({x, y} : Set F) = ⊤

def KSmooth {Om : Type u} [Field Om] (f : Om[X]) (g : ℕ) : Prop :=
  1 ≤ g ∧ (2 : Om) ≠ 0 ∧ Squarefree f ∧ (f.natDegree = 2 * g + 1 ∨ f.natDegree = 2 * g + 2)

variable {Om F : Type u} [Field Om] [Field F] [Algebra Om F] {f : Om[X]}

def KCurve.IsFirstChartPoint (C : KCurve Om F f) (V : B.HPlace Om F) (a b : Om) : Prop :=
  V.1.valuation (C.x - algebraMap Om F a) < 1 ∧ V.1.valuation (C.y - algebraMap Om F b) < 1

def KCurve.IsSecondChartPoint (C : KCurve Om F f) (g : ℕ) (V : B.HPlace Om F) (u w : Om) : Prop :=
  V.1.valuation (C.x⁻¹ - algebraMap Om F u) < 1 ∧
    V.1.valuation (C.y / C.x ^ (g + 1) - algebraMap Om F w) < 1

def KCurve.Lifts (C : KCurve Om F f) (σ : Om ≃+* Om) (s : F ≃+* F) : Prop :=
  (∀ c : Om, s (algebraMap Om F c) = algebraMap Om F (σ c)) ∧ s C.x = C.x ∧ s C.y = C.y

variable (O : ValuationSubring Om)

variable {O}

end K
end PadicSections

end
