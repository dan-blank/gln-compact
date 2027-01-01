import GaussianModel.MaassForms.TwoLegs.Reciprocity.ClassField.ChebotarevCovers
import GaussianModel.MaassForms.TwoLegs.Reciprocity.ClassField.KummerField
import GaussianModel.MaassForms.RichFields.RichSubfields
import GaussianModel.MaassForms.TwoLegs.Square.ArtinThetaCodes
import GaussianModel.Foundations.Motives.NumberFields.Cover.Tower
import GaussianModel.Foundations.Theta.Rational
import GaussianModel.Foundations.Hecke.CompactDual

noncomputable section
namespace Maass.Legs.ReciprocityClassField.ClassField
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Filter Topology
open GaussianFoundations.Ideles (Place Onto pnorm primeClass)
open scoped IsMulCommutative

variable {F : Type} [Field F] [NumberField F] {Y Y₀ Z : Flow} {q : Onto F Y} {q₀ : Onto ℚ Y₀}

variable (q q₀) in
structure Norms where
  two : Module.finrank ℚ F = 2
  bar : Y →ₜ* Y
  norm : Y →ₜ* Y₀
  incl : Y₀ →ₜ* Y
  bar_bar (c) : bar (bar c) = c
  pos_bar (c) : Y.pos (bar c) = Y.pos c
  pos_norm (c) : Y₀.pos (norm c) = Y.pos c
  incl_norm (c) : incl (norm c) = c * bar c
  incl_real (t) : incl (Y₀.real t) = Y.real (2 * t)
  bar_prime : ∀ V ∈ 𝓝 1, ∀ᶠ p : Nat.Primes in cofinite, ∀ 𝔭 𝔮, 𝔭 ≠ 𝔮 → pnorm 𝔭 = p → pnorm 𝔮 = p → bar (q.map (primeClass 𝔭)) / q.map (primeClass 𝔮) ∈ V
  norm_prime : ∀ V ∈ 𝓝 1, ∀ᶠ p : Nat.Primes in cofinite, ∀ 𝔭 v, pnorm 𝔭 = p → pnorm v = p → norm (q.map (primeClass 𝔭)) / q₀.map (primeClass v) ∈ V

variable {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {Θ : Integers.Theta L} {div : Place F → L.Div} {div₀ : Place ℚ → L.Div}
  {ι : Type} [Finite ι] {X : L.Sub ι} {N : Cover Θ Z} {z g γ : Z} {c : Y}

end Maass.Legs.ReciprocityClassField.ClassField
