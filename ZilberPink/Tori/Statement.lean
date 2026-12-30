import Mathlib
import AbelianVarieties.IsogenyEstimate.Statement
import ZilberPink.ModularCurves.Statement
import ZilberPink.Modular.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkTori

open NumberField IsDedekindDomain

noncomputable section

open Classical in
def projectiveRadicalNorm (K : Type) [Field K] [NumberField K] {ι : Type} (x : ι → K) : ℝ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K),
    if ∃ i j : ι, v.valuation K (x i) ≠ v.valuation K (x j) then (Ideal.absNorm v.asIdeal : ℝ) else 1

def logProjectiveRadical (K : Type) [Field K] [NumberField K] {ι : Type} (x : ι → K) : ℝ :=
  Real.log (projectiveRadicalNorm K x) / (Module.finrank ℚ K : ℝ)

def relBound (A : ℝ) (B : ℕ) (K₀ K : Type) [Field K₀] [NumberField K₀] [Field K] [NumberField K]
    {ι : Type} (x : ι → K) : ℝ :=
  A * (logProjectiveRadical K x + IsogenyEstimate.logRootDiscriminant K) + A * (Module.finrank ℚ K : ℝ) ^ B * (1 + IsogenyEstimate.logRootDiscriminant K₀)

def TermsRel : Prop :=
  ∀ m μ : ℕ, ∃ (A : ℝ) (B : ℕ), ∀ (K₀ K : Type) [Field K₀] [NumberField K₀] [Field K] [NumberField K]
    [Algebra K₀ K], Module.finrank K₀ K ≤ μ → ∀ x : Fin (m + 1) → K, (∀ i, x i ≠ 0) →
      ∑ i, x i = 0 → ∃ i j : Fin (m + 1), i ≠ j ∧ IsogenyEstimate.hgt (x i / x j) ≤ relBound A B K₀ K x

def mon {F : Type} [Field F] {n : ℕ} (a : Fin n → ℤ) (x : Fin n → F) : F := ∏ i, x i ^ a i

def Tor {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  q.IsPrime ∧ ∀ i : Fin n, MvPolynomial.X i ∉ q

def TorusZeroLocus {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {x | x ∈ ZilberPinkModularCurves.ComplexZeroSet q ∧ ∀ i, x i ≠ 0}

def relRank {n : ℕ} (Y : Set (Fin n → ℂ)) : ℕ :=
  Module.finrank ℤ (Submodule.span ℤ {a : Fin n → ℤ | ∀ x ∈ Y, mon a x = 1})

def defect {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℤ :=
  (n : ℤ) - (relRank (TorusZeroLocus q) : ℤ) - (ZilberPinkModular.transcendenceDimension q : ℤ)

end

end ZilberPinkTori
