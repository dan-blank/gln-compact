import Mathlib
import AnabelianGeometry.Foundations.Ordinarity.Frobenius.Model
import AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.Statements
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

noncomputable section

variable {q : ℕ} {k F : Type u} [Field k] [Field F] [Algebra k F]

def Pic0ClassOfDegZero (D : HDiv k F) (hD : D.deg = 0) : PicardZero k F :=
  QuotientAddGroup.mk (⟨D, hD⟩ : DegreeZeroDivisors k F)

namespace FrobeniusModel

variable (m : FrobeniusModel q k F)

def piP : PicardZero k F →+ PicardZero k F := PicardZero.push placeDegreeAutInvariant_holds m.pi

def G : Set (PicardZero k F) := {x | m.piP x = x}

def T0 : Set (PicardZero k F) := {x | m.piP x = x ∧ ∃ n : ℕ, ((2 * q) ^ n) • x = 0}

def N0 : ℕ := Nat.card m.G / Nat.card m.T0

def A : Set (PicardZero k F) := {M | m.N0 • M = 0 ∧ m.piP M = m.Q • M}

end FrobeniusModel

end

end O
end PadicSections
