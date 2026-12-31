import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

abbrev Idx (J t : ℕ) : Type := (Fin J × Fin 3) ⊕ Fin t

structure Src (K : Type) [Field K] where
  k : Type
  [fk : Field k]
  [ak : Algebra k K]
  c : k
  S : Set (ValuationSubring K)
  J : ℕ
  t : ℕ
  h : Idx J t → K
  cw : Fin 3 → k
  la : Fin J → (n : ℕ) → ZMod n
  s : Fin t → Fin 3 → (n : ℕ) → ZMod (Nat.card k ^ n - 1)

attribute [instance] Src.fk Src.ak

variable {K : Type} [Field K]

def PlacesOverSubfield (k : Type) [Field k] [Algebra k K] : Set (ValuationSubring K) :=
  {v | v ≠ ⊤ ∧ ∀ x : k, algebraMap k K x ∈ v}

abbrev qq (X : Src K) : ℕ := Nat.card X.k

structure TeichmullerMapData (k : Type) [Field k] (p : ℕ) [Fact p.Prime] where
  om : AlgebraicClosure k → PadicAlgCl p
  mul : ∀ x y, om (x * y) = om x * om y
  zero : om 0 = 0
  root : ∀ x, x ≠ 0 → ∃ n, 1 ≤ n ∧ om x ^ (p ^ n - 1) = 1
  sep : ∀ x y, ‖om x - om y‖ < 1 → x = y

variable {p : ℕ} [Fact p.Prime]

def TeichmullerWittSubring (k : Type) [Field k] (om : TeichmullerMapData k p) (Q : ℕ) : Subring (PadicAlgCl p) :=
  Subring.closure ((fun x : ℤ_[p] => ((x : ℚ_[p]) : PadicAlgCl p)) '' Set.univ ∪
    om.om '' {x | x ^ Q = x})

section H0

variable {p : ℕ} {F : Type} [Field F] {ka K' : Type} [Field ka] [Field K'] [Algebra ka K']
  [Algebra F K'] {c : F}

def Concl (p : ℕ) (c : F) (th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)) : Prop :=
  ∃ (j' : Cl (RatFunc F) → Cl K') (N : ℕ) (f : Cl K'), ConstIso p j' ∧ 1 ≤ N ∧
    f ≠ 0 ∧ f ∈ IntermediateField.adjoin K' (kSet (K := K') p) ∧
    ∀ n : ℕ, ¬ p ∣ n → ∀ y : MaximalSolvablePrimeToPExtension₂ p c, (y : Cl (RatFunc F)) ^ n = ratFuncVariableInClosure →
      ∀ w : Cl K', w ^ n = f → ∀ g ∈ barPart (K := K') p ⊤,
        j' ((th g y : Cl (RatFunc F)) / y) ^ N = g w / w

def fF (c : F) : Fin 3 → Cl (RatFunc F)
  | 0 => ratFuncVariableInClosure
  | 1 => ratFuncVariableInClosure - 1
  | 2 => ratFuncVariableInClosure - algebraMap F (Cl (RatFunc F)) c

end H0

end KummerReductionSourceData
end G
end PadicSections
