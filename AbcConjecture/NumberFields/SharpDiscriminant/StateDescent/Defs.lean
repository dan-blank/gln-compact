module
public import AbcConjecture.NumberFields.SharpDiscriminant.Statements.AuxiliaryPolynomial
public import AbcConjecture.NumberFields.SharpDiscriminant.Statements.RationalSystems

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.StateDescentLemmas
open AbcNumberFields AbcNumberFields.SharpDiscriminant.Core MvPolynomial NumberField IsDedekindDomain

def l1Norm {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

def Small (X b : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop := P.totalDegree ≤ b ∧ l1Norm P ≤ X ^ b

section Symbols
variable {L : Type} [Field L]

deriving DecidableEq, Fintype

variable {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)

end Symbols

def charCoeff {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) : Fin d → ℚ :=
  fun i => (Algebra.lmul ℚ F x₀).charpoly.coeff i

end AbcNumberFields.SharpDiscriminant.StateDescentLemmas
