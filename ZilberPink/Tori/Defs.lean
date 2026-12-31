import Mathlib
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Statements
import ZilberPink.Modular.Reduction.Statement
import ZilberPink.Modular.ModularTorusCounting.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkTori

open Filter NumberField IsDedekindDomain ZilberPinkModular.Z ZilberPinkModularCurves IsogenyEstimate

noncomputable section

def mn {F ι : Type} [Field F] [Fintype ι] (a : ι → ℤ) (x : ι → F) : F := ∏ i, x i ^ a i

def pw {F ι κ : Type} [Field F] [Fintype ι] (b : κ → ι → ℤ) (x : ι → F) : κ → F := fun l => mn (b l) x

def HasNonzeroCoords {F ι : Type} [Field F] (x : ι → F) : Prop := ∀ i, x i ≠ 0

def td (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] (x : ι → F) : ℕ :=
  (ZilberPinkModular.rk C (Set.range x)).toNat

def st {F ι : Type} (x : ℕ → ι → F) : ι → ZilberPinkModular.Z.Star F := fun i => Germ.ofFun fun m => x m i

instance charZeroStar (F : Type) [Field F] [CharZero F] : CharZero (ZilberPinkModular.Z.Star F) :=
  charZero_of_injective_ringHom
    (RingHom.injective ((Germ.coeRingHom hyp).comp (Pi.constRingHom ℕ F) : F →+* ZilberPinkModular.Z.Star F))

abbrev algS (C F : Type) [Field C] [Field F] [Algebra C F] : Algebra (ZilberPinkModular.Z.Star C) (ZilberPinkModular.Z.Star F) :=
  (starHom (algebraMap C F)).toAlgebra

def tdS (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] (x : ℕ → ι → F) : ℕ :=
  letI := algS C F
  td (ZilberPinkModular.Z.Star C) (st x)

def hS {F ι : Type} [Field F] [CharZero F] [Fintype ι] (x : ι → F) : ℝ := ∑ i, hgt (x i)

def cj {F ι : Type} [Field F] [Algebra ℚ F] (σ : F ≃ₐ[ℚ] F) (x : ι → F) : ι → F := fun i => σ (x i)

def dg {F ι : Type} [Field F] [Algebra ℚ F] (x : ι → F) : ℕ :=
  Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range x))

def B4 : Prop :=
  (∀ (C E E' ι : Type) [Field C] [Field E] [Field E'] [Algebra C E] [Algebra C E'] [Fintype ι]
    (x : ι → E) (y : ι → E'),
    (∀ G : MvPolynomial ι C, MvPolynomial.aeval x G = 0 → MvPolynomial.aeval y G = 0) → td C y ≤ td C x) ∧
  (∀ (E E' ι κ : Type) [Field E] [Field E'] [CharZero E] [CharZero E'] [Fintype ι] [Fintype κ]
    (x : ι → E) (y : ι → E') (b : κ → ι → ℤ), HasNonzeroCoords x → HasNonzeroCoords y →
    (∀ G : MvPolynomial ι ℤ, MvPolynomial.aeval x G = 0 ↔ MvPolynomial.aeval y G = 0) →
      td ℚ (pw b x) = td ℚ (pw b y) ∧ td ℚ x = td ℚ y) ∧
  (∀ (C E ι κ π : Type) [Field C] [Field E] [CharZero C] [CharZero E] [Algebra C E] [Fintype ι]
    [Fintype κ] [Fintype π] (p : π → E) (y : ι → E) (b : κ → ι → ℤ),
    (∀ l, pw b y l ∈ IntermediateField.adjoin C (Set.range p)) →
      td C (Sum.elim p y) + td ℚ (pw b y) ≤ td C p + td ℚ y) ∧
  ∀ (C E ι : Type) [Field C] [Field E] [Algebra C E] [Fintype ι] (x : ι → E),
    ∃ I : Finset ι, I.card = td C x ∧ AlgebraicIndependent C (fun i : I => x i) ∧
      ∀ i, IsAlgebraic (IntermediateField.adjoin C (Set.range fun i : I => x i)) (x i)

def NuLe (F : Type) [Field F] [NumberField F] {ι : Type} (y : ι → F) (θ : ℝ) : Prop :=
  ∀ T : Finset (HeightOneSpectrum (𝓞 F)), (∀ v ∈ T, ∃ i, v.valuation F (y i) ≠ 1) →
    ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ (Module.finrank ℚ F : ℝ) * θ

def TameConjugateCondition {F : Type} [Field F] [CharZero F] {n : ℕ} (u : Fin n → F) (θ : ℝ) : Prop :=
  ∀ σ : F ≃ₐ[ℚ] F, cj σ u ≠ u → ∃ b : Fin n → ℤ, mn b (cj σ u / u) ≠ 1 ∧ hgt (mn b (cj σ u / u)) ≤ θ

def up {Om : Type} [Field Om] [Algebra ℚ Om] {F : IntermediateField ℚ Om} {n : ℕ} (u : Fin n → F) :
    Fin n → Om := fun i => (u i : Om)

def P3 : Prop :=
  ∀ (Om : Type) [Field Om] [NumberField Om] [IsGalois ℚ Om] (F : IntermediateField ℚ Om) (n μ : ℕ)
    (u : Fin n → F) (θ : ℝ) (H : Subgroup (Om ≃ₐ[ℚ] Om)), HasNonzeroCoords u → 0 ≤ θ → NuLe F u θ → TameConjugateCondition (up u) θ →
    F.fixingSubgroup ≤ H → ((fun σ => cj σ (up u)) '' (H : Set (Om ≃ₐ[ℚ] Om))).ncard ≤ μ →
    ∀ T : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v ∈ T, ∃ w : HeightOneSpectrum (𝓞 Om), w.asIdeal.LiesOver v.asIdeal ∧
        ∃ σ ∈ H, σ ∈ Ideal.inertia (Om ≃ₐ[ℚ] Om) w.asIdeal ∧ cj σ (up u) ≠ up u) →
      ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
        (Module.finrank ℚ F : ℝ) * (θ + 2 * (μ : ℝ) ^ 2 * (θ + 1))

def P5 : Prop :=
  ∀ (Om : Type) [Field Om] [NumberField Om] [IsGalois ℚ Om] (K : IntermediateField ℚ Om) (n μ : ℕ)
    (s : Fin n → K) (θ : ℝ) (H : Subgroup (Om ≃ₐ[ℚ] Om)) (Ps : Finset ℕ), HasNonzeroCoords s → 0 ≤ θ → NuLe K s θ →
    TameConjugateCondition (up s) θ → IntermediateField.adjoin ℚ (Set.range (up s)) = K → K.fixingSubgroup ≤ H →
    ((fun σ => cj σ (up s)) '' (H : Set (Om ≃ₐ[ℚ] Om))).ncard ≤ μ →
    (∀ p : ℕ, p.Prime → p ∉ Ps → Module.finrank ℚ K < p ∧ ∀ w : HeightOneSpectrum (𝓞 Om),
      (p : 𝓞 Om) ∈ w.asIdeal → Ideal.inertia (Om ≃ₐ[ℚ] Om) w.asIdeal ≤ H) →
    ∃ K1 : IntermediateField ℚ K, Module.finrank K1 K ≤ μ ∧
      logRootDiscriminant K1 ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p ∧
      logRootDiscriminant K ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p + μ * (θ + 2 * (μ : ℝ) ^ 2 * (θ + 1))

def R2 : Prop :=
  ∀ (A B L : Type) [CommRing A] [CommRing B] [IsDomain B] [Field L] [IsAlgClosed L] [Algebra A B]
    [Algebra.IsIntegral A B], Function.Injective (algebraMap A B) →
      ∀ φ : A →+* L, ∃ ψ : B →+* L, ∀ a, ψ (algebraMap A B a) = φ a

end

end ZilberPinkTori
