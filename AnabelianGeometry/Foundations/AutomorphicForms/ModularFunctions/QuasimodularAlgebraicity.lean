import AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.PoissonSummation

open NumberField Complex

set_option linter.unusedVariables false

namespace PadicSections.G.HilbertQuasimodularForms

noncomputable section

theorem isDomain_mvPowerSeries₂ (σ K : Type) [Field K] : IsDomain (MvPowerSeries σ K) := NoZeroDivisors.to_isDomain _

attribute [local instance] isDomain_mvPowerSeries₂

abbrev MeromorphicPowerSeries (F : Type) [Field F] [NumberField F] : Type := MvPowerSeries (T F) (HolomorphicFractionField F)

abbrev SeriesFractionAlgClosure (F : Type) [Field F] [NumberField F] [IsDomain (HolomorphicFunctionRing F)] : Type :=
  AlgebraicClosure (FractionRing (MeromorphicPowerSeries F))

def iS {F : Type} [Field F] [NumberField F] [IsDomain (HolomorphicFunctionRing F)] : MeromorphicPowerSeries F →+* SeriesFractionAlgClosure F :=
  (algebraMap (FractionRing (MeromorphicPowerSeries F)) (SeriesFractionAlgClosure F)).comp (algebraMap (MeromorphicPowerSeries F) (FractionRing (MeromorphicPowerSeries F)))

def iP {F : Type} [Field F] [NumberField F] [IsDomain (HolomorphicFunctionRing F)] : P F →+* SeriesFractionAlgClosure F := (iS (F := F)).comp MvPolynomial.coeToMvPowerSeries.ringHom

@[reducible] def seriesFractionAlgClosureAlgebra {F : Type} [Field F] [NumberField F] [IsDomain (HolomorphicFunctionRing F)] : Algebra (P F) (SeriesFractionAlgClosure F) := (iP (F := F)).toAlgebra

attribute [local instance] seriesFractionAlgClosureAlgebra

def IsQuasimodularRatio {F : Type} [Field F] [NumberField F] [IsDomain (HolomorphicFunctionRing F)] (M : ℕ) (W : T F → ℤ) (v : SeriesFractionAlgClosure F) : Prop :=
  ∃ (W' : T F → ℤ) (h h' : (T F → ℂ) → ℂ) (Φ Φ' : MvPolynomial (T F) ((T F → ℂ) → ℂ)) (Ψ Ψ' : P F),
    IsQuasimodular₂ (Γ F M) (W' + W) h Φ ∧ IsQuasimodular₂ (Γ F M) W' h' Φ' ∧ Lift Φ Ψ ∧ Lift Φ' Ψ' ∧ Ψ' ≠ 0 ∧ v * iP Ψ' = iP Ψ

def K0 {F : Type} [Field F] [NumberField F] [IsDomain (HolomorphicFunctionRing F)] : Subfield (SeriesFractionAlgClosure F) := Subfield.closure {v | ∃ M : ℕ, M ≠ 0 ∧ IsQuasimodularRatio M (fun _ => 0) v}

def IsAlgebraicQuotient {F : Type} [Field F] [NumberField F] [IsDomain (HolomorphicFunctionRing F)] (U x : SeriesFractionAlgClosure F) : Prop := IsAlgebraic (K0 (F := F)) (x / U)

def BB {F : Type} [Field F] [NumberField F] [IsDomain (HolomorphicFunctionRing F)] (U x : SeriesFractionAlgClosure F) : Set (Ideal (P F)) :=
  {I | ∃ (β : P F) (x' : SeriesFractionAlgClosure F), Prime β ∧ I = Ideal.span {β} ∧
    Polynomial.aeval x' (minpoly (K0 (F := F)) (x / U)) = 0 ∧ ¬ Gd β (U * x')}

def Up {F : Type} [Field F] (b : GL (Fin 2) F) : Prop := HasTotallyPositiveDet b ∧ (b : Matrix (Fin 2) (Fin 2) F) 1 0 = 0

def IsAlgebraicSeriesRatioData {F : Type} [Field F] [NumberField F] [IsDomain (HolomorphicFunctionRing F)] (a : 𝓞 F → ℤ) (M : ℕ) (U : SeriesFractionAlgClosure F) (G : MeromorphicPowerSeries F) : Prop :=
  M ≠ 0 ∧ U ≠ 0 ∧ IsQuasimodularRatio M (fun _ => 2) U ∧
    (∃ f : HolomorphicFunctionRing F, (∀ z : H F, (f : H F → ℂ) z = ev (fun ν => ((a ν : ℤ) : ℂ)) z) ∧
      MvPowerSeries.constantCoeff G = algebraMap (HolomorphicFunctionRing F) (HolomorphicFractionField F) f) ∧
    IsAlgebraicQuotient U (iS G) ∧ ∀ n : ℕ, IsQuasimodularRatio M (fun _ => 0) (((minpoly (K0 (F := F)) (iS G / U)).coeff n : K0 (F := F)) : SeriesFractionAlgClosure F)

def BranchSetEmptyAt {F : Type} [Field F] [NumberField F] [IsDomain (HolomorphicFunctionRing F)] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω) : Prop :=
  ∀ (N N₁ : ℕ) (a : 𝓞 F → ℤ), 4 ∣ N → N ≠ 0 → N₁ ≠ 0 → HasHeckeRecurrence N a → HasAdicSeriesApproximation Ω abv N₁ a →
    ∀ (M : ℕ) (U : SeriesFractionAlgClosure F) (G : MeromorphicPowerSeries F), IsAlgebraicSeriesRatioData a M U G → BB U (iS G) = ∅

def Y4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω), Dat F Ω abv → ∀ [IsDomain (HolomorphicFunctionRing F)], BranchSetEmptyAt Ω abv hΩ

end

end PadicSections.G.HilbertQuasimodularForms
