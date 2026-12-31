import Mathlib
import AnabelianGeometry.Foundations.Families.ArtinSchreier.FixedPointSystem

noncomputable section

namespace PadicSections
namespace G

open Polynomial

open Classical in
def PreimageInBaseField {F : Type} [Field F] (u : AlgebraicClosure F) : F :=
  if h : ∃ a : F, algebraMap F (AlgebraicClosure F) a = u then h.choose else 0

open Classical in
def FrobeniusPowFixedRoots (F : Type) [Field F] [Fintype F] (m : ℕ) : Finset (AlgebraicClosure F) :=
  ((X : (AlgebraicClosure F)[X]) ^ (Fintype.card F ^ m) - X).roots.toFinset

def FrobeniusOrbitTrace (F : Type) [Field F] [Fintype F] (m : ℕ) (u : AlgebraicClosure F) :
    AlgebraicClosure F :=
  ∑ i ∈ Finset.range m, u ^ (Fintype.card F ^ i)

def FrobeniusOrbitNorm (F : Type) [Field F] [Fintype F] (m : ℕ) (u : AlgebraicClosure F) :
    AlgebraicClosure F :=
  ∏ i ∈ Finset.range m, u ^ (Fintype.card F ^ i)

def QuadraticPolyCharacter {F : Type} [Field F] (ψ χ : F → AlgebraicClosure ℚ) (t₀ : F) (f : F[X]) :
    AlgebraicClosure ℚ :=
  let n := f.natDegree
  let a₁ : F := if 1 ≤ n then f.coeff (n - 1) else 0
  let a₂ : F := if 2 ≤ n then f.coeff (n - 2) else 0
  ψ (a₁ ^ 2 - 2 * a₂ - t₀ * a₁) * χ ((-1) ^ n * f.coeff 0)

abbrev MonicIrreduciblePoly (F : Type) [Field F] : Type := {f : F[X] // f.Monic ∧ Irreducible f}

end G
end PadicSections
