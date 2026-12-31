import AbcConjecture.NumberFields.FieldSide.Statements

noncomputable section
namespace AbcNumberFields.F
open NumberField Module AbcNumberFields.UniformInequality MvPolynomial
open AbcFoundations.WittJets.PrimeClasses (ex)

structure PointElementBounds (F : Type) [Field F] [NumberField F] (r : ℕ) where
  a : 𝓞 F
  c : 𝓞 F
  ua : Fin (r ^ 2 + 1) → 𝓞 F
  ub : Fin (r ^ 2 + 1) → 𝓞 F
  uc : Fin (r ^ 2 + 1) → 𝓞 F
  na : ℤ
  nb : ℤ
  nc : ℤ
  a₂ : 𝓞 F
  b₂ : 𝓞 F
  c₂ : 𝓞 F
  ζ : 𝓞 F
  α : 𝓞 F
  ξ : 𝓞 F
  β : 𝓞 F
  sa : ℤ
  sb : ℤ
  s₀ : 𝓞 F
  t₀ : 𝓞 F
  M₀ : ℤ
  ea : (na : 𝓞 F) * a = (∏ j, ua j ^ ex r j) * a₂
  eb : (nb : 𝓞 F) * (c - a) = (∏ j, ub j ^ ex r j) * b₂
  ec : (nc : 𝓞 F) * c = (∏ j, uc j ^ ex r j) * c₂
  eα : ζ * α = sa
  eβ : ξ * β = sb
  eM : s₀ * a + t₀ * c = M₀
  hc : c ≠ 0
  hn : na ≠ 0 ∧ nb ≠ 0 ∧ nc ≠ 0 ∧ sa ≠ 0 ∧ sb ≠ 0 ∧ M₀ ≠ 0

namespace PointElementBounds
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : PointElementBounds F r)
def M₁ : ℤ := R.sa ^ r * R.sb ^ r * R.na * R.nb * R.nc
def μ : ℤ := R.M₀ * R.M₁
def U : 𝓞 F := ∏ j, R.ua j ^ ex r j
def V : 𝓞 F := ∏ j, R.ub j ^ ex r j
def a₁ : 𝓞 F := R.ζ ^ r * (R.sb : 𝓞 F) ^ r * R.nb * R.nc * R.a₂
def b₁ : 𝓞 F := R.ξ ^ r * (R.sa : 𝓞 F) ^ r * R.na * R.nc * R.b₂
def c₁ : 𝓞 F := (R.sa : 𝓞 F) ^ r * (R.sb : 𝓞 F) ^ r * R.na * R.nb * R.c₂
def s' : 𝓞 F := (R.s₀ + R.t₀) * R.a₁
def t' : 𝓞 F := R.t₀ * R.b₁
def φ : 𝓞 F := (∏ j, R.ua j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) * (∏ j, R.uc j ^ (ex r j - 1))
end PointElementBounds

def letterMap {F : Type} [Field F] [NumberField F] {r : ℕ} (R : PointElementBounds F r) : FieldLetter r → 𝓞 F
  | Sum.inl i => ![R.α, R.β, (R.μ : 𝓞 F) * R.U * R.a₁, (R.μ : 𝓞 F) * R.V * R.b₁,
      (R.μ : 𝓞 F) * R.M₁ * R.a, (R.μ : 𝓞 F) * R.M₁ * (R.c - R.a), (R.μ : 𝓞 F) * R.M₁ * R.c,
      (R.μ : 𝓞 F) ^ 2, R.t₀, R.s₀ + R.t₀, R.φ] i
  | Sum.inr (Sum.inl i) => ![R.t' * R.c₁, R.s' * R.c₁, R.t' * R.a₁ - R.s' * R.b₁] i
  | Sum.inr (Sum.inr vj) => ![R.ua, R.ub, R.uc] vj.1 vj.2

def LetterRelations : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (R : PointElementBounds F r) (i : Fin 7),
  aeval (letterMap R) (rel r i) = 0

end AbcNumberFields.F
