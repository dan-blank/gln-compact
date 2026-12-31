module
public import AbcConjecture.NumberFields.Foundations.NumberFieldDefs

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.BinaryForm
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField AbcNumberFields.UniformInequality IsDedekindDomain
open AbcFoundations.WittJets.PrimeClasses (ex)

abbrev Letter (r : ℕ) : Type := Fin 9 ⊕ Fin (r ^ 2 + 1)

namespace Letter
variable {r : ℕ}
abbrev numer : Letter r := .inl 0
abbrev denom : Letter r := .inl 1
abbrev beta : Letter r := .inl 2
abbrev core : Letter r := .inl 3
abbrev zeta : Letter r := .inl 4
abbrev rest : Letter r := .inl 5
abbrev lead : Letter r := .inl 6
abbrev bezoutA : Letter r := .inl 7
abbrev bezoutB : Letter r := .inl 8
abbrev part (j : Fin (r ^ 2 + 1)) : Letter r := .inr j
end Letter

section Relations
variable (R : Type) [CommRing R] (r : ℕ)

def formValue (G : MvPolynomial (Fin 2) R) : MvPolynomial (Letter r) R := aeval ![X Letter.numer, X Letter.denom] G

def partPower : MvPolynomial (Letter r) R := ∏ j, X (Letter.part j) ^ ex r j

def partGain : MvPolynomial (Letter r) R := ∏ j, X (Letter.part j) ^ (ex r j - 1)

def relation (K' : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) : Fin 5 → MvPolynomial (Letter r) R :=
  ![C s₀ ^ r * formValue R r G - X Letter.beta ^ r * X Letter.core,
    C n₀ * formValue R r G - partPower R r * X Letter.rest,
    X Letter.zeta * X Letter.beta - C s₀,
    X Letter.lead - X Letter.numer ^ K' * partGain R r,
    X Letter.bezoutA * X Letter.numer + X Letter.bezoutB * X Letter.denom - C M]

end Relations

def degBound (s l m : ℕ) : ℕ := 2 * TT m * (l + s)
def leadExp (s l m : ℕ) : ℕ := TT m * (l - (2 * s + 1))
def betaExp (r s l m : ℕ) : ℕ := TT m * ((r - 1) * l - (s + 1) * r)
def clearExp (s l m : ℕ) : ℕ := (m + 1) * degBound s l m
def leadPow (q m : ℕ) : ℕ := 4 * q * (m + 1)
def aExp (q s l m : ℕ) : ℕ := leadPow q m * leadExp s l m
def stepBase (q s l m κ : ℕ) : ℕ := aExp q s l m + κ + 1
def stageExp (d q s l m κ : ℕ) : ℕ → ℕ
  | 0 => leadExp s l m
  | j + 1 => (8 * d) ^ (j + 1) * stepBase q s l m κ
def pointWeight (q r : ℕ) (τ : Letter r → ℝ) : ℝ :=
  max (τ Letter.numer) (max (τ Letter.denom) ((r * τ Letter.beta + τ Letter.core) / q))
def stageSize (d q r s l m κ : ℕ) (τ : Letter r → ℝ) : ℕ → ℝ
  | 0 => d * ((aExp q s l m + degBound s l m) * pointWeight q r τ - betaExp r s l m * τ Letter.beta)
  | j + 1 => (d * (aExp q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1), (stageExp d q s l m κ (i + 1) : ℝ)) *
      pointWeight q r τ
def sizeBound (d q r s l m κ : ℕ) : ℕ :=
  100 * d * q * r ^ 4 * (leadPow q m + clearExp s l m + aExp q s l m + stageExp d q s l m κ (d + 1))

section Certificate
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def framePoint (θ : WittVector p K) (e : ℕ) : Pt p (Fin 2) (O K (constDepth 3 (m + 1))) :=
  ![uni p (constDepth 3 (m + 1)) K 0,
    WittVector.map (C : K →+* O K (constDepth 3 (m + 1))) θ * uni p (constDepth 3 (m + 1)) K 0 +
      uni p (constDepth 3 (m + 1)) K 1 ^ e * uni p (constDepth 3 (m + 1)) K 2]

def frameOrd (θ : WittVector p K) (e : ℕ) (g : ℝ) : Submodule K (O K (constDepth 2 (m + 1))) :=
  ⨅ I : Mon (constDepth 2 (m + 1)), (ordGe p K m (g - (e + m + 1) * deg p 1 I)).comap
    ((ev K _ (framePoint p K m θ e)).toLinearMap ∘ₗ D p K I)

def formClass {q : ℕ} (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ) : Submodule K (O K (constDepth 2 (m + 1))) :=
  weightedDegreeLE p _ K 1 (2 * (T * (l + s))) ⊓
    ⨅ (v : Fin q) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), frameOrd p K m (θ v) e (T * ((e - 1) * l - s * e))

def formClassO {q : ℕ} (θ : Fin q → WittVector p K) (r : ℕ) (l T s δ : ℝ) : Submodule K (O K (constDepth 2 (m + 1))) :=
  Submodule.span K {x | ∃ P ∈ formClass p K m θ r l T s, ∃ A ∈ weightedDegreeLE p _ K 1 δ, x = P * A}

end Certificate

end AbcNumberFields.BinaryForm
