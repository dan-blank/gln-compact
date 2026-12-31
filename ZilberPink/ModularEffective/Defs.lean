import Mathlib
import ZilberPink.ModularEffective.Statement
import ZilberPink.ModularCurvesEffective.Defs
import ZilberPink.Modular.Reduction.Statement
import ZilberPink.Tori.Defs
import ZilberPink.ModularCurvesEffective.Khovanskii.Defs
import ZilberPink.Khovanskii.IndexedPointStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularEffective

open ZilberPinkModularCurves ZilberPinkModular ModularCurvesEffective MvPolynomial Filter Topology
open ZilberPinkModular.Z (PointSpecialDimLe Shape mapPolysToComplex)
open ZilberPinkTori (td)

noncomputable section

section
variable (K : Type) {F F' ι I : Type} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
def HasRelationOfDegreeLe₂ (δ : ℕ) (y : ι → F) (S : Finset ι) : Prop :=
  ∃ G : MvPolynomial ι K, G ≠ 0 ∧ G.totalDegree ≤ δ ∧ (∀ i ∈ G.vars, i ∈ S) ∧ aeval y G = 0
def IsBoundedDeformation (δ e : ℕ) (η : ι → F) (y : ι → F') : Prop :=
  (∀ G : MvPolynomial ι K, aeval η G = 0 → aeval y G = 0) ∧
  (∀ G : MvPolynomial ι K, G.totalDegree ≤ e → aeval y G = 0 → aeval η G = 0) ∧
  ∀ S : Finset ι, AlgebraicIndependent K (fun i : S => η i) ∨ HasRelationOfDegreeLe₂ K δ η S
variable {K}
def evK (t : I → F) (u : F) (m : Polynomial (MvPolynomial I K)) : F :=
  Polynomial.eval₂ (aeval t : MvPolynomial I K →ₐ[K] F).toRingHom u m
end

def RelationStatement₂ : Prop :=
  ∀ (K F I ι : Type) [Field K] [Field F] [Algebra K F] [Fintype I] [Fintype ι] (M δ : ℕ) (t : I → F) (η : ι → F)
    (m : ι → Polynomial (MvPolynomial I K)) (G : MvPolynomial ι K), Fintype.card I ≤ M → Fintype.card ι ≤ M → M ≤ δ →
    2 ≤ δ → (∀ j, (m j).natDegree ≤ δ ∧ (∀ k, ((m j).coeff k).totalDegree ≤ δ) ∧ aeval t (m j).leadingCoeff ≠ 0 ∧
      evK t (η j) (m j) = 0) → G.totalDegree ≤ δ → aeval η G ≠ 0 → ∃ R : Polynomial (MvPolynomial I K),
        R.coeff 0 ≠ 0 ∧ (R.coeff 0).totalDegree ≤ δ ^ (2 * M + 4) ∧ evK t (aeval η G) R = 0

def LiftingStatement₂ : Prop :=
  ∀ (K Ω F I ι : Type) [Field K] [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra K Ω] [Algebra K F] [Fintype ι]
    (t : I → Ω) (z : I → F) (y : ι → F) (m : ι → Polynomial (MvPolynomial I K)), AlgebraicIndependent K t →
    (∀ j, aeval z (m j).leadingCoeff ≠ 0 ∧ evK z (y j) (m j) = 0) → ∃ η : ι → Ω, (∀ j, evK t (η j) (m j) = 0) ∧
      ∀ G : MvPolynomial (I ⊕ ι) K, aeval (Sum.elim t η) G = 0 → aeval (Sum.elim z y) G = 0

structure Pos {n : ℕ} (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)) : Prop where
  cnt : Countable k
  qb : algebraicClosure ℚ ℂ ≤ k
  mem : ∀ i, i ∈ J ↔ IsAlgebraic k (x i)
  sub : I ⊆ T1
  ne : I.Nonempty
  ind : AlgebraicIndependent k fun i : I => x i
  alg : ∀ i, IsAlgebraic (IntermediateField.adjoin k (x '' (I : Set (Fin n)))) (x i)
  existsModularRelation : ∀ i, i ∉ J → ∃ a ∈ T1, ∃ N, ModRel N (x i) (x a)

def IsConstantOverAlgebraicCurves {ι : Type} [Fintype ι] (g : KhovanskiiBound.Fn ι) (Λ : Finset ι) (p : ι → ℝ) : Prop :=
  ∀ H : ι → Polynomial (Polynomial ℝ), ∀ᶠ x in 𝓝 p, g x = 0 → (∃ t, ∀ l ∈ Λ,
    (H l).map (Polynomial.evalRingHom t) ≠ 0 ∧ (H l).evalEval t (x l) = 0) → ∀ i, i ∉ Λ → x i = p i

def Dat {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℕ} (K : KhovanskiiBound.Cls c) (S : ℕ) (L : List (KhovanskiiBound.Fn ι)) (g : KhovanskiiBound.Fn ι)
    (Λ : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)) : Prop :=
  K.ok S L ∧ g ∈ KhovanskiiBound.W L ^ S ∧ 1 ≤ T ∧
    (∀ p, ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ S ∧ ∀ x, eval x F = g (Λ.piecewise x p)) ∧
    ∀ p ∈ P, g p = 0 ∧ (∀ l ∈ Λ, |p l| ≤ T ∧ ∃ k : ℤ, p l = k) ∧ ∀ p' ∈ P,
      (g (Λ.piecewise p' p) = 0 → IsConstantOverAlgebraicCurves g Λ (Λ.piecewise p' p)) ∧ ((∀ i, i ∉ Λ → p i = p' i) → p = p')

def UniformDatum : Prop :=
  ∀ (c : ℕ) (K : KhovanskiiBound.Cls c) (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (KhovanskiiBound.Fn ι)) (g : KhovanskiiBound.Fn ι)
    (Λ : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)), Dat K S L g Λ T P → ∀ p' ∈ P, (∀ p ∈ P, g (Λ.piecewise p' p) = 0) →
      P.card ≤ KhovanskiiBound.tw (c + 1) S

def RelationLowering : Prop :=
  ∀ (c : ℕ) (K : KhovanskiiBound.Cls c) (ι : Type) [Fintype ι] [DecidableEq ι] (S e : ℕ) (L : List (KhovanskiiBound.Fn ι)) (g : KhovanskiiBound.Fn ι)
    (Λ J : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)), Dat K S L g Λ T P → S ≤ e → e ≤ 2 ^ (2 * S) → J ⊆ Λ →
    (∀ j ∈ Λ, j ∉ J → KhovanskiiBound.RelOn ((2 * e) ^ S) (insert j J) P) → P.Nonempty →
      ∃ P', KhovanskiiBound.Part (KhovanskiiBound.tw (Λ.card + c + 8) S * T ^ (8 * (S : ℝ) ^ 2 / e)) P P' ∧
        (KhovanskiiBound.RelOn ((2 * e) ^ S) J P' ∨ ∃ p' ∈ P', ∀ p ∈ P', g (Λ.piecewise p' p) = 0)

def EffectivePointCount : Prop :=
  ∀ (c : ℕ) (K : KhovanskiiBound.Cls c) (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (KhovanskiiBound.Fn ι)) (g : KhovanskiiBound.Fn ι)
    (Λ : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)), Dat K S L g Λ T P →
      (P.card : ℝ) ≤ KhovanskiiBound.tw (Λ.card + c + 11) S * T ^ (1 / (S : ℝ))

def IsNonzeroPolynomialOn {k ι : Type} [Field k] (K : Set k) (δ : ℕ) (S : Finset ι) (G : MvPolynomial ι k) : Prop :=
  G ≠ 0 ∧ G.totalDegree ≤ δ ∧ G.vars ⊆ S ∧ ∀ m, G.coeff m ∈ K

def LeadingCoeffNode : Prop :=
  ∀ (k ι : Type) [Field k] [Fintype ι] [DecidableEq ι] (n δ : ℕ) (K : Subfield k) (I : Finset ι) (G : ι → MvPolynomial ι k),
    Fintype.card ι ≤ n → n ≤ δ → 2 ≤ δ → (∀ j, j ∉ I → IsNonzeroPolynomialOn K δ (insert j I) (G j)) →
    ∃ (R : ι → MvPolynomial ι k) (Qs : Finset (Ideal (MvPolynomial ι k))), Qs.card ≤ δ ^ n ∧
      (∀ j, IsNonzeroPolynomialOn K δ I (R j) ∧ (j ∉ I → ∀ x, eval x (R j) ≠ 0 → {u | eval (Function.update x j u) (G j) = 0}.Finite)) ∧
      (∀ q' ∈ Qs, q'.IsPrime ∧ (∀ j, j ∉ I → G j ∈ q') ∧ (∀ F ∈ q', F.vars ⊆ I → F = 0) ∧ ∀ e F, δ ≤ e →
        IsNonzeroPolynomialOn K e Finset.univ F → F ∉ q' → ∃ R' ∈ q' ⊔ Ideal.span {F}, IsNonzeroPolynomialOn K (e ^ (2 * n + 4)) I R') ∧
      ∀ q : Ideal (MvPolynomial ι k), q.IsPrime → (∀ j, j ∉ I → G j ∈ q) → (∃ j, R j ∈ q) ∨ ∃ q' ∈ Qs, q' ≤ q

def EffectiveTreeProperty : Prop :=
  ∀ (n δ : ℕ) (K : IntermediateField ℚ ℂ) (f : ℕ → ℕ) (𝒬 : Set (Ideal (MvPolynomial (Fin n) ℂ))), n ≤ δ → 2 ≤ δ →
    Monotone f → (∀ x, x ≤ f x) → (∀ q ∈ 𝒬, q.IsPrime) →
    (∀ e q', δ ≤ e → q'.IsPrime → DegSt K e q' → ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ f e ∧
      (∀ F ∈ Fs, IsNonzeroPolynomialOn (K : Set ℂ) (f e) Finset.univ F ∧ F ∉ q') ∧ ∀ q ∈ 𝒬, q' < q → ∃ F ∈ Fs, F ∈ q) →
    𝒬.Finite ∧ 𝒬.ncard ≤ ((fun e => f e ^ 2 ^ (n + 5))^[n + 1] δ) ^ (n + 1) ^ 2 ∧
      ∀ q ∈ 𝒬, DegSt K ((fun e => f e ^ 2 ^ (n + 5))^[n + 1] δ) q

end

end ModularEffective
