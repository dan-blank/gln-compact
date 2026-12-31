import AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.FourierExpansions

open NumberField Complex

set_option linter.unusedVariables false

namespace PadicSections.G.HilbertQuasimodularForms

noncomputable section

def dual {F : Type} [Field F] [NumberField F] (𝔞 : Ideal (𝓞 F)) : Set F :=
  {ξ | ∀ x ∈ 𝔞, ∃ n : ℤ, Algebra.trace ℚ F (ξ * (x : F)) = n}

def LocalizationImageSubalgebra {A 𝕃 : Type} [CommRing A] [Field 𝕃] [Algebra A 𝕃] (β : A) : Subalgebra A 𝕃 :=
  Algebra.adjoin A {y | ∃ s : A, s ∉ Ideal.span {β} ∧ y = (algebraMap A 𝕃 s)⁻¹}

def Gd {A 𝕃 : Type} [CommRing A] [Field 𝕃] [Algebra A 𝕃] (β : A) (x : 𝕃) : Prop :=
  ∃ R : Subalgebra (LocalizationImageSubalgebra (𝕃 := 𝕃) β) 𝕃, x ∈ R ∧ Module.Finite (LocalizationImageSubalgebra (𝕃 := 𝕃) β) R ∧
    Algebra.FormallyUnramified (LocalizationImageSubalgebra (𝕃 := 𝕃) β) R

def U0 : Prop :=
  ∀ (σ : Type) [Fintype σ] (k : Type) [Field k] [CharZero k] (𝕃 : Type) [Field 𝕃] [Algebra (MvPolynomial σ k) 𝕃],
    Function.Injective (algebraMap (MvPolynomial σ k) 𝕃) →
    ∀ x : 𝕃, IsAlgebraic (MvPolynomial σ k) x →
      {I : Ideal (MvPolynomial σ k) | ∃ β, Prime β ∧ I = Ideal.span {β} ∧ ¬ Gd β x}.Finite

def U1 : Prop :=
  ∀ (σ : Type) [Fintype σ] (k : Type) [Field k] [CharZero k] (𝕃 : Type) [Field 𝕃]
    [Algebra (MvPowerSeries σ k) 𝕃] [Algebra (MvPolynomial σ k) 𝕃],
    Function.Injective (algebraMap (MvPowerSeries σ k) 𝕃) →
    (∀ p : MvPolynomial σ k, algebraMap (MvPolynomial σ k) 𝕃 p =
      algebraMap (MvPowerSeries σ k) 𝕃 (p : MvPowerSeries σ k)) →
    ∀ x : MvPowerSeries σ k, (∀ β : MvPolynomial σ k, Prime β → Gd β (algebraMap (MvPowerSeries σ k) 𝕃 x)) →
      ∃ p : MvPolynomial σ k, (p : MvPowerSeries σ k) = x

def am {F : Type} [Field F] [NumberField F] (ν : 𝓞 F) : ℤ :=
  ∑ᶠ (p : 𝓞 F × 𝓞 F) (_ : p ∈ {p : 𝓞 F × 𝓞 F | (4 : 𝓞 F) ∣ p.1 - 1 ∧ (4 : 𝓞 F) ∣ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = ν}),
    IntegerNormOfAlgebraicInteger p.1

end

end PadicSections.G.HilbertQuasimodularForms
