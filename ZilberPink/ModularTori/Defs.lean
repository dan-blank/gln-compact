import Mathlib
import ZilberPink.Tori.Defs
import ZilberPink.ModularTori.Statement
import ZilberPink.Modular.AxSchanuel.Statement
import ZilberPink.Modular.Reduction.Ultrapower

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularTori

open Filter NumberField IsDedekindDomain ZilberPinkModularCurves IsogenyEstimate ZilberPinkTori
open ZilberPinkModular.Z (hyp AnalyticOnUnitIntervalAlgebra OpenUnitInterval LargeOrbitBoundWith)

noncomputable section

structure Base : Prop where
  b1 : B1
  b2 : B2
  b3 : B3
  b4 : B4
  b5 : B5
  b6 : B6
  b7 : B7
  ext : DerivationExtension
  res : TorusResidueLemma
  ax : TorusAxTheorem
  p1 : P1
  p2 : P2
  p3 : P3
  p4 : P4
  p7 : P7
  r4 : ZilberPinkTori.R4
  r5 : ZilberPinkTori.R5
  t2 : ZilberPinkTori.T2
  t3 : ZilberPinkTori.T3

open Classical in
def PartitionLattice {α : Type} (Cst : α → Prop) (R : α → α → Prop) : Submodule ℤ (α → ℤ) :=
  Submodule.span ℤ ({v | ∃ i, Cst i ∧ v = Pi.single i 1} ∪
    {v | ∃ i k, R i k ∧ v = Pi.single i 1 - Pi.single k 1})

def SupportedLattice {α : Type} (T : Finset α) : Submodule ℤ (α → ℤ) := PartitionLattice (fun i => i ∈ T) fun i k => i = k

def ModularDependenceLattice {α : Type} (x : α → ℂ) : Submodule ℤ (α → ℤ) :=
  PartitionLattice (fun i => IsCMValue (x i)) fun i k => ∃ N, ModRel N (x i) (x k)

def ModularRelationLattice {α : Type} (x : α → ℂ) : Submodule ℤ (α → ℤ) :=
  PartitionLattice (fun i => IsAlgebraic ℚ (x i)) fun i k => ∃ N, ModRel N (x i) (x k)

def EventuallyModularRelated {α : Type} (x : ℕ → α → ℂ) (i k : α) : Prop := ∃ N, ∀ᶠ m in hyp, ModRel N (x m i) (x m k)

def SequenceModularLattice {α : Type} (x : ℕ → α → ℂ) : Submodule ℤ (α → ℤ) :=
  PartitionLattice (fun i => ∃ c, IsCMValue c ∧ ∀ᶠ m in hyp, x m i = c) (EventuallyModularRelated x)

def ModularRelationLatticeStar {α : Type} (x : ℕ → α → ℂ) : Submodule ℤ (α → ℤ) :=
  PartitionLattice (fun i => ∀ᶠ m in hyp, IsAlgebraic ℚ (x m i)) (EventuallyModularRelated x)

def cx {α : Type} (x : α → Qb) : α → ℂ := fun i => (x i : ℂ)

def pr {F α ι : Type} (x : ℕ → α → F) (y : ℕ → ι → F) : ℕ → α ⊕ ι → F := fun m => Sum.elim (x m) (y m)

def X2 {a n : ℕ} (x : ℕ → Fin a → Qb) (y : ℕ → Fin n → Qb) (m : ℕ) : ℕ := dg (pr x y m) + 2
def h2 {a n : ℕ} (x : ℕ → Fin a → Qb) (y : ℕ → Fin n → Qb) (m : ℕ) : ℝ := hS (x m) + hS (y m)

def Core2At (a n : ℕ) : Prop :=
  ∀ (x : ℕ → Fin a → Qb) (y : ℕ → Fin n → Qb), (∀ m, HasNonzeroCoords (y m)) → SequenceModularLattice (fun m => cx (x m)) = ⊥ →
    EventualRelationLattice y = ⊥ → ∀ᶠ m in hyp, rkZ (ModularDependenceLattice (cx (x m))) + rkZ (Lam (y m)) ≤ td ℚ (st (pr x y))

def IsMinimalModularTorusSequence {a n : ℕ} (x : ℕ → Fin a → Qb) (y : ℕ → Fin n → Qb) : Prop :=
  ∀ (T : Finset (Fin a)) (k : ℕ) (b : Fin k → Fin n → ℤ), (T ≠ Finset.univ ∨ k < n) →
    LinearIndependent ℤ b → ∀ᶠ m in hyp, td ℚ (st (pr x y)) + T.card + k <
      td ℚ (st (pr (fun m (i : T) => x m i) fun m => pw b (y m))) + rkZ (SupportedLattice T ⊔ ModularDependenceLattice (cx (x m))) +
        rkZ (Submodule.span ℤ (Set.range b) ⊔ Lam (y m))

def IsBadModularTorusSequence {a n : ℕ} (x : ℕ → Fin a → Qb) (y : ℕ → Fin n → Qb) : Prop :=
  0 < a + n ∧ (∀ m, HasNonzeroCoords (y m)) ∧ SequenceModularLattice (fun m => cx (x m)) = ⊥ ∧ EventualRelationLattice y = ⊥ ∧ IsMinimalModularTorusSequence x y

def LOx : Prop := ∃ c κ : ℝ, LargeOrbitBoundWith c κ

open Classical in
def N1 : Prop :=
  ∀ (α : Type) [Fintype α] (Cst : α → Prop) (R : α → α → Prop), Equivalence R →
    (∀ i k, R i k → Cst i → Cst k) →
    (∀ v : α → ℤ, v ∈ PartitionLattice Cst R ↔ ∀ i, ¬ Cst i → ∑ k ∈ Finset.univ.filter (fun k => R i k), v k = 0) ∧
    (∃ T : Finset α, (∀ i ∈ T, ¬ Cst i) ∧ (∀ i ∈ T, ∀ k ∈ T, R i k → i = k) ∧
      ∀ i, ¬ Cst i → ∃ k ∈ T, R k i) ∧
    (∀ T : Finset α, (∀ i ∈ T, ¬ Cst i) → (∀ i ∈ T, ∀ k ∈ T, R i k → i = k) →
      T.card + rkZ (PartitionLattice Cst R) ≤ Fintype.card α) ∧
    (∀ T : Finset α, (∀ i, ¬ Cst i → ∃ k ∈ T, R k i) → Fintype.card α ≤ T.card + rkZ (PartitionLattice Cst R)) ∧
    ∀ T : Finset α, rkZ (SupportedLattice T) = T.card ∧
      SupportedLattice T ⊔ PartitionLattice Cst R = PartitionLattice (fun i => Cst i ∨ ∃ k ∈ T, R k i) R ∧
      rkZ (SupportedLattice T ⊓ PartitionLattice Cst R) = rkZ (PartitionLattice (fun i : T => Cst i) fun i k : T => R i k)

def N2 : Prop :=
  (∀ x : ℂ, ModRel 1 x x) ∧ (∀ N x y, ModRel N x y → ModRel N y x ∧ 1 ≤ N ∧ (IsCMValue x ↔ IsCMValue y) ∧
    (IsAlgebraic ℚ x ↔ IsAlgebraic ℚ y)) ∧
  (∀ N M x y w, ModRel N x y → ModRel M y w → ∃ K ≤ N * M, ModRel K x w) ∧
  (∀ N x, {y | ModRel N x y}.Finite ∧ {y | ModRel N x y}.ncard ≤ N ^ 4) ∧
  (∀ x, (IsCMValue x ↔ ∃ N, 2 ≤ N ∧ ModRel N x x) ∧ (IsCMValue x → IsAlgebraic ℚ x)) ∧
  (∀ N, 2 ≤ N → {x | ModRel N x x}.Finite) ∧
  (∀ (σ : Gam) (x y : Qb) (N : ℕ), (ModRel N (σ x : Qb) (σ y : Qb) ↔ ModRel N x y) ∧
    (IsCMValue (σ x : Qb) ↔ IsCMValue x)) ∧
  ∀ (α : Type) [Fintype α] (x : ℕ → α → ℂ), Equivalence (EventuallyModularRelated x) ∧
    (∀ i k, EventuallyModularRelated x i k → (∃ c, IsCMValue c ∧ ∀ᶠ m in hyp, x m i = c) → ∃ c, IsCMValue c ∧ ∀ᶠ m in hyp, x m k = c) ∧
    (∀ᶠ m in hyp, SequenceModularLattice x ≤ ModularDependenceLattice (x m)) ∧ ∀ᶠ m in hyp, ModularRelationLatticeStar x ≤ ModularRelationLattice (x m)

instance isDomain_analytic : IsDomain AnalyticOnUnitIntervalAlgebra := ZilberPinkModular.Z.UltrafilterGermLemmas.R3a_holds

def M1 : Prop :=
  ∀ (a n : ℕ) (x : ℕ → Fin a → Qb) (y : ℕ → Fin n → Qb), (∀ a' n', a' + n' < a + n → Core2At a' n') →
    (∀ m, HasNonzeroCoords (y m)) → SequenceModularLattice (fun m => cx (x m)) = ⊥ → EventualRelationLattice y = ⊥ →
    (∀ᶠ m in hyp, td ℚ (st (pr x y)) < rkZ (ModularDependenceLattice (cx (x m))) + rkZ (Lam (y m))) → IsBadModularTorusSequence x y

def M2 : Prop :=
  ∀ (a n : ℕ) (x : ℕ → Fin a → Qb) (y : ℕ → Fin n → Qb), IsBadModularTorusSequence x y →
    (∀ σ : ℕ → Gam, IsBadModularTorusSequence (fun m => cj (σ m) (x m)) fun m => cj (σ m) (y m)) ∧
    (∀ L : ℕ, ∀ᶠ m in hyp, NoSmallOrthogonalExponent (y m) L) ∧
    (∀ᶠ m in hyp, ∀ l, IsCMValue (x m l) ∨ ∃ l', l' ≠ l ∧ ∃ N, ModRel N (x m l) (x m l')) ∧
    ∀ N0 : ℕ, ∀ᶠ m in hyp, ∀ l l' N, ZilberPinkModularCurves.Rel N (cx (x m)) l l' → N0 < N

def Pairs {a c : ℕ} (pp : Fin c → Fin a × Fin a) (T : Finset (Fin a)) (x : Fin a → ℂ) : Prop :=
  (∀ i ∈ T, ¬ IsCMValue (x i)) ∧ (∀ i ∈ T, ∀ k ∈ T, (∃ N, ModRel N (x i) (x k)) → i = k) ∧
    (∀ e, ((pp e).1 = (pp e).2 ∧ IsCMValue (x (pp e).1)) ∨
      ((pp e).1 ∈ T ∧ (pp e).2 ∉ T ∧ ∃ N, ModRel N (x (pp e).1) (x (pp e).2))) ∧
    ∀ l, l ∉ T → ∃ e, (pp e).2 = l

open Classical in
def GenOut {a n : ℕ} (x : Fin a → Qb) (y : Fin n → Qb) (ξ : Fin a → ℂ) (η : Fin n → ℂ) : Prop :=
  (∀ G : MvPolynomial (Fin a ⊕ Fin n) Qb, MvPolynomial.aeval (Sum.elim ξ η) G = 0 →
    MvPolynomial.aeval (Sum.elim x y) G = 0) ∧ 0 < td Qb (Sum.elim ξ η) ∧
  rkZ (SupportedLattice (Finset.univ.filter fun i => IsAlgebraic ℚ (ξ i)) ⊔ ModularDependenceLattice (cx x)) + rkZ (RelationLatticeModConstants Qb η ⊔ Lam y) ≤
    rkZ (ModularRelationLattice ξ) + rkZ (RelationLatticeModConstants Qb η) + td Qb (Sum.elim ξ η)

def C2 : Prop :=
  ∀ (a n c c' : ℕ) (pp : Fin c → Fin a × Fin a) (T : Finset (Fin a))
    (Gs : Finset (MvPolynomial (ZilberPinkModular.MixedModularTorusCount.Kap a n) ℂ)) (b : Fin c' → Fin n → ℤ) (p : ZilberPinkModular.MixedModularTorusCount.Kap a n → ℂ)
    (x : Fin a → Qb) (y : Fin n → Qb), ZilberPinkModular.MixedModularTorusCount.HasModularTorusAnalyticArc pp Gs b p → ZilberPinkModular.MixedModularTorusCount.un p = Sum.elim (cx x) (cx y) →
    Pairs pp T (cx x) → (∀ v ∈ Lam y, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range b)) →
      ∃ (ξ : Fin a → ℂ) (η : Fin n → ℂ), HasNonzeroCoords η ∧ (∀ G ∈ Gs, MvPolynomial.eval (Sum.elim ξ η) G = 0) ∧
        GenOut x y ξ η

def C1 : Prop :=
  ∀ a n : ℕ, ∃ j : ℕ, ∀ (c c' S : ℕ) (pp : Fin c → Fin a × Fin a)
    (Gs : Finset (MvPolynomial (ZilberPinkModular.MixedModularTorusCount.Kap a n) ℂ)) (b : Fin c' → Fin n → ℤ) (x : Fin a → Qb)
    (y : Fin n → Qb), 2 ≤ S → HasNonzeroCoords y → dg (Sum.elim x y) ≤ S → hS x + hS y ≤ S →
    (∀ e, ∃ N ≤ S, ZilberPinkModularCurves.Rel N (cx x) (pp e).1 (pp e).2) → (∀ l, mn (b l) y = 1 ∧ ∀ i, |b l i| ≤ (S : ℤ)) →
    (∀ G ∈ Gs, MvPolynomial.eval (Sum.elim (cx x) (cx y)) G = 0) →
      ∃ ζ : ZilberPinkModular.MixedModularTorusCount.Kap a n → ℂ, ZilberPinkModular.MixedModularTorusCount.un ζ = Sum.elim (cx x) (cx y) ∧
        ∃ d : ZilberPinkModular.MixedModularTorusCount.Dta c c' → ℤ, ZilberPinkModular.MixedModularTorusCount.GdG pp Gs ((S : ℝ) ^ j) b d ζ

def HasModularTorusArcs {a n : ℕ} (x : ℕ → Fin a → Qb) (y : ℕ → Fin n → Qb) : Prop :=
  ∃ (σ : ℕ → Gam) (ξ : ℕ → Fin a → ℂ) (η : ℕ → Fin n → ℂ), (∀ m, HasNonzeroCoords (η m)) ∧
    (∀ G : MvPolynomial (Fin a ⊕ Fin n) ℚ, (∀ᶠ m in hyp, MvPolynomial.aeval (pr x y m) G = 0) →
      ∀ᶠ m in hyp, MvPolynomial.aeval (pr ξ η m) G = 0) ∧
    ∀ᶠ m in hyp, GenOut (cj (σ m) (x m)) (cj (σ m) (y m)) (ξ m) (η m)

def C3 : Prop :=
  LOx → ∀ (a n : ℕ) (x : ℕ → Fin a → Qb) (y : ℕ → Fin n → Qb), IsBadModularTorusSequence x y →
    (∃ j : ℕ, ∀ᶠ m in hyp, h2 x y m ≤ (X2 x y m : ℝ) ^ j) → HasModularTorusArcs x y

def C4 : Prop := ∀ (a n : ℕ) (x : ℕ → Fin a → Qb) (y : ℕ → Fin n → Qb), IsBadModularTorusSequence x y → HasModularTorusArcs x y → False

def R4m : Prop :=
  ∀ (α ι : Type) [Fintype α] [Fintype ι] (x : ℕ → α → Qb) (y : ℕ → ι → Qb) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) →
    (∀ m, HasNonzeroCoords (y m)) → ∃ (ξ : ℕ → α → ℂ) (η : ℕ → ι → ℂ), (∀ m, HasNonzeroCoords (η m)) ∧
      (∀ G : MvPolynomial (α ⊕ ι) ℤ,
        MvPolynomial.aeval (st (pr ξ η)) G = 0 ↔ MvPolynomial.aeval (st (pr x y)) G = 0) ∧
      ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, (∀ b : ι → ℤ, (∀ i, |b i| ≤ (X m : ℤ) ^ j) →
        (mn b (y m) = 1 → mn b (η m) = 1) ∧ (b ∈ RelationLatticeModConstants Qb (η m) → hgt (mn b (y m)) ≤ (X m : ℝ) ^ j')) ∧
        (∀ i k N, N ≤ X m ^ j → (ModRel N (x m i) (x m k) ↔ ModRel N (ξ m i) (ξ m k))) ∧
        ∀ i, IsAlgebraic ℚ (ξ m i) → hgt (x m i) ≤ (X m : ℝ) ^ j'

def R6 : Prop :=
  LOx → ∀ (a n : ℕ) (x : ℕ → Fin a → Qb) (y : ℕ → Fin n → Qb) (A : ℕ → Fin n → Fin n → ℤ)
    (σ : ℕ → ℕ → Gam), IsBadModularTorusSequence x y → Proj y (X2 x y) A →
    (∀ k m, pw (A m) (cj (σ k m) (y m)) = pw (A m) (y m)) →
      ∃ i, 1 ≤ i ∧ i ≤ a + n + 1 ∧ ∃ r φ j, ∀ᶠ m in hyp,
        DepAt (X2 x y) (fun k m => cj (σ k m) (y m)) i r φ j m (cj (σ i m) (y m)) ∧
        ∀ l, hgt (x m l) ≤ (X2 x y m : ℝ) ^ j ∨
          ∃ k < i, ∃ l', ∃ N ≤ r, ModRel N (σ k m (x m l') : Qb) (σ i m (x m l) : Qb)

def R7 : Prop :=
  LOx → ∀ (a n : ℕ) (x : ℕ → Fin a → Qb) (y : ℕ → Fin n → Qb) (A : ℕ → Fin n → Fin n → ℤ), IsBadModularTorusSequence x y →
    Proj y (X2 x y) A → ∃ t0 j : ℕ, ∀ᶠ m in hyp, ∃ cl : Gam → Fin (t0 + 1), ∀ σ τ : Gam,
      pw (A m) (cj σ (y m)) = pw (A m) (y m) → pw (A m) (cj τ (y m)) = pw (A m) (y m) → cl σ = cl τ →
        (∀ l, hgt (σ (y m l) / τ (y m l)) ≤ (X2 x y m : ℝ) ^ j) ∧
          ∀ l, hgt (x m l) ≤ (X2 x y m : ℝ) ^ j ∨ σ (x m l) = τ (x m l)

def ModularTorusGaloisOrbit {a n : ℕ} (x : Fin a → Qb) (y u : Fin n → Qb) (Y : ℝ) : Set (Fin a ⊕ Fin n → Qb) :=
  (fun σ => cj σ (Sum.elim x y)) ''
    {σ | σ ∈ Fix y u Y ∧ ∀ (τ : Gam) (l : Fin a), hgt (x l) ≤ Y → σ (τ (x l)) = τ (x l)}

def R8 : Prop :=
  LOx → ∀ (a n : ℕ) (x : ℕ → Fin a → Qb) (y : ℕ → Fin n → Qb) (A : ℕ → Fin n → Fin n → ℤ), IsBadModularTorusSequence x y →
    Proj y (X2 x y) A → ∃ μ j0 : ℕ, ∀ᶠ m in hyp, ∀ Y : ℝ, (X2 x y m : ℝ) ^ j0 ≤ Y →
      (ModularTorusGaloisOrbit (x m) (y m) (pw (A m) (y m)) Y).ncard ≤ μ

def P5a : Prop :=
  ∀ (Om : Type) [Field Om] [NumberField Om] [IsGalois ℚ Om] (K : IntermediateField ℚ Om) (μ : ℕ)
    (Θ : ℝ) (H : Subgroup (Om ≃ₐ[ℚ] Om)) (Ps : Finset ℕ), K.fixingSubgroup ≤ H →
    K.fixingSubgroup.relIndex H ≤ μ →
    (∀ p : ℕ, p.Prime → p ∉ Ps → Module.finrank ℚ K < p ∧ ∀ w : HeightOneSpectrum (𝓞 Om),
      (p : 𝓞 Om) ∈ w.asIdeal → Ideal.inertia (Om ≃ₐ[ℚ] Om) w.asIdeal ≤ H) →
    (∀ T : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v ∈ T, (∃ p : ℕ, p.Prime ∧ p ∉ Ps ∧ (p : 𝓞 K) ∈ v.asIdeal) ∧
        ∃ w : HeightOneSpectrum (𝓞 Om), w.asIdeal.LiesOver v.asIdeal ∧ ∃ σ ∈ H,
          σ ∈ Ideal.inertia (Om ≃ₐ[ℚ] Om) w.asIdeal ∧ σ ∉ K.fixingSubgroup) →
      ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ (Module.finrank ℚ K : ℝ) * Θ) →
    ∃ K1 : IntermediateField ℚ K, Module.finrank K1 K ≤ μ ∧
      logRootDiscriminant K1 ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p ∧
      logRootDiscriminant K ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p + μ * Θ

def HasBoundedNumberField {a n : ℕ} (x : Fin a → Qb) (y : Fin n → Qb) (c : ℕ) (E1 E : ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : K →+* Qb) (x' : Fin a → K) (y' : Fin n → K)
    (K1 : IntermediateField ℚ K), (∀ i, φ (x' i) = x i) ∧ (∀ i, φ (y' i) = y i) ∧
      Module.finrank ℚ K ≤ c * dg (Sum.elim x y) ∧ Module.finrank K1 K ≤ c ∧ logRootDiscriminant K1 ≤ E1 ∧
      logRootDiscriminant K ≤ E ∧ NuLe K y' E ∧ ∀ l, hgt (x l) ≤ E ∨
        ∃ lam : K, lam ≠ 0 ∧ lam ≠ 1 ∧ ZilberPinkModular.S.jl lam = x' l ∧ NuLe K ![lam, 1 - lam] E

def P6 : Prop :=
  ∀ a n μ : ℕ, ∃ c : ℕ, ∀ Kk : ℕ, 1024 ≤ Kk → ∃ M : ℕ, ∀ (Q1 Q2 Nlo Nhi : ℕ) (x : Fin a → Qb)
    (y : Fin n → Qb) (A : Fin n → Fin n → ℤ) (Y : ℝ), HasNonzeroCoords y → 1 ≤ Q1 → 1 ≤ Q2 → M ≤ Nlo → (M : ℝ) ≤ Y →
    NoSmallOrthogonalExponent y (Q1 ^ (n * n)) → NoSmallOrthogonalExponent (pw A y) (Q2 ^ (n * n)) → (ModularTorusGaloisOrbit x y (pw A y) Y).ncard ≤ μ →
    (∀ l, hgt (x l) ≤ Y ∨ (¬ IsCMValue (x l) ∧ ∃ l' N, Nlo ≤ N ∧ N ≤ Nhi ∧ ModRel N (x l) (x l'))) →
      HasBoundedNumberField x y c (((dg (Sum.elim x y) : ℝ) + 2) ^ c * (Y + hS (pw A y) / Q2 + Nhi + 1))
        (((dg (Sum.elim x y) : ℝ) + 2) ^ c * (Y + hS (pw A y) / Q2 + Nhi + 1) +
          c * (hS x + hS y) * (1 / Q1 + 1 / Kk + (Nlo : ℝ) ^ (-(1 / 6 : ℝ))))

def Large2 {a n : ℕ} (x : ℕ → Fin a → Qb) (y : ℕ → Fin n → Qb) : Prop :=
  ∀ j : ℕ, ∀ᶠ m in hyp, (X2 x y m : ℝ) ^ j < h2 x y m

def IsThinModularTorusSequence {a n : ℕ} (x : ℕ → Fin a → Qb) (y : ℕ → Fin n → Qb) : Prop :=
  ∃ c : ℕ, ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∀ᶠ m in hyp,
    HasBoundedNumberField (x m) (y m) c (h2 x y m / (X2 x y m : ℝ) ^ j) (ε * h2 x y m)

def E1 : Prop :=
  LOx → ∀ (a n : ℕ) (x : ℕ → Fin a → Qb) (y : ℕ → Fin n → Qb), IsBadModularTorusSequence x y → Large2 x y → IsThinModularTorusSequence x y
def E2 : Prop :=
  TermsRel → ∀ (a n : ℕ) (x : ℕ → Fin a → Qb) (y : ℕ → Fin n → Qb), IsBadModularTorusSequence x y → Large2 x y → IsThinModularTorusSequence x y → False

def G1 : Prop :=
  ∀ (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)), Sub a n q → ∀ P ∈ ComplexZeroSet q,
    (∀ F : MvPolynomial (Fin (a + n)) Qb, MvPolynomial.aeval P F = 0 →
      MvPolynomial.map (algebraMap Qb ℂ) F ∈ q) →
      HasNonzeroCoords (torusCoordinates P) ∧ defect a n q = (a : ℤ) + n - rkZ (ModularDependenceLattice (modularCoordinates P)) - rkZ (Lam (torusCoordinates P)) - ZilberPinkModular.transcendenceDimension q

def O1 : Prop :=
  ∀ (a n : ℕ) (p : Ideal (MvPolynomial (Fin (a + n)) ℂ)), Sub a n p →
    ∃ S : Finset (MvPolynomial (Fin (a + n)) ℂ), (∀ F ∈ S, F ∉ p) ∧
      ∀ q, Sub a n q → p ≤ q → defect a n q < defect a n p → ∃ F ∈ S, F ∈ q

end

end ModularTori
