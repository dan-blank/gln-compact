import Mathlib
import AnabelianGeometry.Foundations.Statements.ArtinSchreierPicard.Part01
import AnabelianGeometry.Foundations.ClassFieldTheory.PrimeExponent.RealCyclicChains
noncomputable section
open Classical Matrix NumberField
namespace PadicSections.G.CyclicCoverCharacterSums
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HR
open ProLSectionsOverRationals (AbsoluteGaloisGroupRat₃ ProLSectionHom sg pi IsOddPrimeMatrixDatum IsUnramifiedWithFrobeniusPoints ActsOnConstantsAs)
open GenusZeroSpecialisation (ClosureResidueField resOr)
open RealQuadraticModularity (Fx pu IsFrobeniusAtValuationSubring)
abbrev Qb := SectionDatumSenTheory.Qb
section D
variable {l : ℕ} [Fact l.Prime] (u : ValuationSubring Qb) (Q : ℕ)
def tm (y : ClosureResidueField u) : Qb := epsilon fun c => c ^ Q = c ∧ resOr u c = y
def hx (x : PruferNode l 3) (j : Fin 3) : ℕ := ⌊fr (x j) * ((Q : ℝ) - 1)⌋₊
def HypergeometricCharacterSum (x : PruferNode l 3) (a : ClosureResidueField u) : Qb :=
  -∑ᶠ z ∈ {z : ClosureResidueField u | z ^ Q = z}, (tm u Q (z ^ hx Q x 0 * (1 - z) ^ hx Q x 1 * (z - a) ^ hx Q x 2))⁻¹
def X2 (x : PruferNode l 3) (a : ClosureResidueField u) : Qb := if Q • x = x then HypergeometricCharacterSum u Q x a * HypergeometricCharacterSum u Q (-x) a else HypergeometricCharacterSum u (Q ^ 2) x a + 2 * Q
def mv (γ : AbsoluteGaloisGroupRat₃) (x : PruferNode l 3) : PruferNode l 3 := fun j => (PrimeExponentGaloisCohomology.cyc l γ).appr (addOrderOf (x j)) • x j
def ct (F : PruferNode l 3 → ℕ) (p f : ℕ) (x : PruferNode l 3) : ℕ := ∑ i ∈ Finset.range f, F (p ^ i • x)
def ty (x : PruferNode l 3) : ℕ := ⌊sm x⌋₊
def t1 (x : PruferNode l 3) : ℕ := if ty x = 1 then 0 else 1
def FixesNodeUpToSign (x : PruferNode l 3) (g : AbsoluteGaloisGroupRat₃) : Prop := mv g x = x ∨ mv g x = -x
variable (W : Subgroup AbsoluteGaloisGroupRat₃) [NumberField (Fx W)]
def IsWeightTypeOfPoint (F : PruferNode l 3 → ℕ) (x : PruferNode l 3) (n : (Fx W →+* Qb) → ℕ) : Prop :=
  ∀ (γ : AbsoluteGaloisGroupRat₃) (τ : Fx W →+* Qb), (∀ a : Fx W, τ a = γ a) → n τ = F (mv γ⁻¹ x)
def wt (n : (Fx W →+* Qb) → ℕ) (𝔭 : Ideal (𝓞 (Fx W))) : ℕ := ∑ τ with ∀ a ∈ 𝔭, u.valuation (τ (a : Fx W)) < 1, n τ
def pw (n : (Fx W →+* Qb) → ℕ) (ν : 𝓞 (Fx W)) : Qb := ∏ τ, τ (ν : Fx W) ^ n τ
def fa (ν : 𝓞 (Fx W)) : Multiset (Ideal (𝓞 (Fx W))) := UniqueFactorizationMonoid.normalizedFactors (Ideal.span {ν})
def AgreesAtPrimesAwayFrom (N : ℕ) (xs : ℕ → ℤ) (Φ : ∀ u : ValuationSubring Qb, ℕ → ClosureResidueField u → Qb) (d : Ideal (𝓞 (Fx W)) → Qb) : Prop :=
  ∀ (p : ℕ) (u : ValuationSubring Qb), p.Prime → ¬ p ∣ N → u.valuation (p : Qb) < 1 →
    ¬ (p : ℤ) ∣ xs p * (xs p - 1) ∧ d (pu W u) = Φ u (Ideal.absNorm (pu W u)) (xs p)
def IsSquareRootIdealFunction (N : ℕ) (x : PruferNode l 3) (xs : ℕ → ℤ) (Y : Ideal (𝓞 (Fx W)) → Qb) (n : (Fx W →+* Qb) → ℕ) : Prop :=
  N ≠ 0 ∧ PadicProModularity.IsNormMultiplicativeIdealSystem W N Y ∧ AgreesAtPrimesAwayFrom W N xs (fun u q a => X2 u q x a) (Y ^ 2) ∧ IsWeightTypeOfPoint W t1 x n
def IsNodeStabilizingSubgroup (x : PruferNode l 3) : Prop := l ≠ 2 ∧ ¬ Wall x ∧ TwoAdicTraceWeights.IsOpenContainingConjugations W ∧ ∀ g ∈ W, FixesNodeUpToSign x g
end D
def Mx : Prop := ∀ (l : ℕ) [Fact l.Prime] (x : PruferNode l 3), mv 1 x = x ∧ (∀ g h, mv (g * h) x = mv g (mv h x) ∧ mv g (-x) = -mv g x) ∧
  IsOpen {g | mv g x = x} ∧ (∀ c, TwoAdicTraceWeights.IsComplexConjugation₇ c → mv c x = -x) ∧ (∀ (p f : ℕ) g u, p.Prime → p ≠ l → u ≠ ⊤ → HE.Fr p g u f → mv g x = p ^ f • x) ∧
  (¬ Wall x → ty x + ty (-x) = 2 ∧ (∀ g, ¬ Wall (mv g x)) ∧ (l ≠ 2 → ∃ g, ty (mv g x) = 1))
def C2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (x : PruferNode l 3) (W : Subgroup AbsoluteGaloisGroupRat₃) [NumberField (Fx W)], IsNodeStabilizingSubgroup W x → ∀ (N : ℕ) xs Y n, (l : ℤ) * discr (Fx W) ∣ N → IsSquareRootIdealFunction W N x xs Y n → ∃ (C : ℝ) (c : ℕ), ∀ ν, PadicProModularity.IsPositiveOneModInIdeal ⊤ N ν →
  IsIntegral ℤ (Y (Ideal.span {ν}) ^ 2 / pw W n ν) ∧
    ∀ σ : Qb →+* ℂ, ‖σ (Y (Ideal.span {ν}) ^ 2 / pw W n ν)‖ ≤ ((C * ((HilbertQuasimodularForms.Tr ν : ℤ) : ℝ)) ^ c) ^ 2
def C3 : Prop := ∀ (l : ℕ) [Fact l.Prime] (x : PruferNode l 3) (W : Subgroup AbsoluteGaloisGroupRat₃) [NumberField (Fx W)], IsNodeStabilizingSubgroup W x → ∃ (N₀ : ℕ) (Ω : IntermediateField ℚ Qb), N₀ ≠ 0 ∧ FiniteDimensional ℚ Ω ∧
  ∀ (N : ℕ) xs Y n ν, N₀ ∣ N → IsSquareRootIdealFunction W N x xs Y n → PadicProModularity.IsPositiveOneModInIdeal ⊤ N ν → ∃ a ∈ Ω, a ^ 2 = Y (Ideal.span {ν}) ^ 2 / pw W n ν
end PadicSections.G.CyclicCoverCharacterSums
