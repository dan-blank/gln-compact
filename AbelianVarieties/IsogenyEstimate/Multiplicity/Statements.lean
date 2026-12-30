import AbelianVarieties.IsogenyEstimate.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.M

open MvPolynomial

noncomputable section

def BracketMatrix {R : Type*} [CommRing R] (a c : R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, 2 * a, 0; -c, 0, a; 0, -2 * c, 0]

section Ring

variable (k : Type*) [CommRing k]

def V : Fin 3 → Derivation k (FiveVariablePolynomialRing k) (FiveVariablePolynomialRing k) := ![e k, h k, ff k]

end Ring

section Setting

variable {kap K : Type*} [Field kap] [Field K] [Algebra kap K]

def BracketMatrixAtPoint (l : K) : Matrix (Fin 3) (Fin 3) K := BracketMatrix (IsogenyEstimate.a l) (1 / 2)

def Setting (s : K) (dd : Derivation kap K K) (l : K) : Prop :=
  Transcendental kap s ∧ Module.Finite (IntermediateField.adjoin kap {s}) K ∧
    dd l ≠ 0 ∧ l ≠ 0 ∧ l ≠ 1

def nab (dd : Derivation kap K K) (l : K) (n : Fin 3 → K) : Fin 3 → K :=
  fun i => dd (n i) - dd l * Matrix.mulVec (BracketMatrixAtPoint l) n i

def nablaWronskian (dd : Derivation kap K K) (l : K) (n : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => (![n, nab dd l n, nab dd l (nab dd l n)] : Fin 3 → Fin 3 → K) j i

end Setting

def M2 : Prop :=
  ∀ (kap K : Type) [Field kap] [CharZero kap] [Field K] [Algebra kap K]
    (s : K) (dd : Derivation kap K K) (l l' : K), Setting s dd l → l' ≠ 0 → l' ≠ 1 →
    ∀ Ψ : Matrix (Fin 3) (Fin 3) K,
      Ψ.map dd = dd l' • (BracketMatrixAtPoint l' * Ψ) - dd l • (Ψ * BracketMatrixAtPoint l) → Ψ 0 2 = 0

def M3 : Prop :=
  ∀ (kap K : Type) [Field kap] [CharZero kap] [Field K] [Algebra kap K]
    (s : K) (dd : Derivation kap K K) (l : K), Setting s dd l →
    ∀ n : Fin 3 → K, n ≠ 0 → (nablaWronskian dd l n).det ≠ 0

end

end IsogenyEstimate.M
