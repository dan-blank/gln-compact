import AbcConjecture.NumberFields.PlaneModel.Main
import AbcConjecture.NumberFields.CurveHeightBound.Statement

noncomputable section
namespace AbcNumberFields.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero D

structure Curve (Ω : Type) [Field Ω] [Algebra Qb Ω] where
  t : Ω
  transcendental : Transcendental Qb t
  finite : FiniteDimensional Qb⟮t⟯ Ω
  d : Derivation Qb Ω Ω
  d_t : d t = 1

namespace Curve
variable {Ω : Type} [Field Ω] [Algebra Qb Ω] (C : Curve Ω)

def Over (v : Place Ω) (b : Qb) (e : ℕ) : Prop := 0 < e ∧ v.1 (C.t - algebraMap Qb Ω b) = exp (-e : ℤ)
end Curve

section Model
variable {K : Type} [Field K] [NumberField K]

def Sized (P : (𝓞 K)[X][X]) (n : ℕ) (Λ : ℝ) : Prop := P.natDegree ≤ n ∧ ∀ i, (P.coeff i).natDegree ≤ n ∧
  ∀ j, Real.log (max 1 (house (((P.coeff i).coeff j : 𝓞 K) : K))) ≤ Λ

variable (K) in
structure Model (δ : ℕ) (Λ : ℝ) where
  g : (𝓞 K)[X][X]
  B : (𝓞 K)[X][X]
  Δ : (𝓞 K)[X]
  R : (𝓞 K)[X]
  monic : g.Monic
  degree : g.natDegree ≤ δ
  weight : ∀ i, (g.coeff i).natDegree ≤ δ * (g.natDegree - i)
  bezout : g ∣ B * derivative g - C Δ
  ne_zero : Δ ≠ 0
  separable : (R.map (algebraMap (𝓞 K) K)).Separable
  zeros : ∃ n, Δ.map (algebraMap (𝓞 K) K) ∣ R.map (algebraMap (𝓞 K) K) ^ n
  sized : Sized g (2 * δ ^ 3) Λ ∧ Sized B (2 * δ ^ 3) Λ ∧ Sized (C Δ) (2 * δ ^ 3) Λ ∧ Sized (C R) (2 * δ ^ 3) Λ

end Model

end AbcNumberFields.PlaneModel
