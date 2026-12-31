module
public import AbcConjecture.NumberFields.TorusDescent.TorusLattice
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.Defs
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.IntegralClosure
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.PolynomialSize
public import AbcConjecture.NumberFields.Statement.Explicit

@[expose] public section

noncomputable section
namespace AbcNumberFields.TorusTowers
open Polynomial AbcNumberFields.SharpDiscriminant.StateDescentLemmas

section Symbols
variable {R : Type} [CommRing R] [Algebra ℚ R]

def companion (n : ℕ) (g : R[X]) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if j.1 + 1 = n then -g.coeff i else if i.1 = j.1 + 1 then 1 else 0

def monicDerivative (n : ℕ) (g : R[X]) : R[X] := ((n + 1 : ℚ)⁻¹) • derivative g

def criticalValues (n k : ℕ) (g : R[X]) : R[X] :=
  (aeval (companion n (monicDerivative n g)) (hasseDeriv k g)).charpoly

def symbols : ℕ → R[X] → List R
  | 0, _ => []
  | n + 1, g => (List.range (n + 1)).map g.coeff ++ symbols n (monicDerivative n g) ++
      (List.range (n + 1)).flatMap fun k => symbols n (criticalValues n k g)

def ofCoeff {d : ℕ} (t : Fin d → R) : R[X] := X ^ d + ∑ i, C (t i) * X ^ (i : ℕ)

def rootSymbols {d : ℕ} (t : Fin d → R) : List R :=
  symbols d (ofCoeff t) ++ symbols d ((-1) ^ d * (ofCoeff t).comp (1 - X))
end Symbols

def SymbolSizes : Prop := (∀ (R S : Type) [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (φ : R →ₐ[ℚ] S) (d : ℕ)
    (t : Fin d → R), rootSymbols (φ ∘ t) = (rootSymbols t).map φ) ∧
  ∀ d : ℕ, let 𝒮 := rootSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
    𝒮.length ≤ 2 * (d + 1).factorial ∧ ∀ f ∈ 𝒮, f.totalDegree ≤ d.factorial ^ 2 ∧
      ∃ F : MvPolynomial (Fin d) ℤ, Small 2 (symbolSize d) F ∧
        F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • f

def SymbolsSplit : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (n : ℕ) (g : (PowerSeries L)[X]),
  g.Monic → g.natDegree = n → (∀ s ∈ symbols n g, PowerSeries.coeff 0 s = 0 → s = 0) →
    ∃ a : Fin n → PowerSeries L, g = ∏ i, (X - C (a i)) ∧ (∀ i, PowerSeries.coeff 0 (a i) = 0 → a i = 0) ∧
      ∀ i j, PowerSeries.coeff 0 (a i) = PowerSeries.coeff 0 (a j) → a i = a j

end AbcNumberFields.TorusTowers
