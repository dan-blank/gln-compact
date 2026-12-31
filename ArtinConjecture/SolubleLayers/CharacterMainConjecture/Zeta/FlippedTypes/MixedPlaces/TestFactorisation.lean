import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.MixedPlaces.ContinuousFunctions
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ThetaClass.Defs
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TateFactors.InverseGamma
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.MixedPlaces
open NumberField Filter Topology Rec
open ThetaClass (nrm)
open scoped Classical
variable {F ι : Type} [Field F] [NumberField F] {p : ℕ} [hp : Fact p.Prime] [Fintype ι] {K : ι → Type} [∀ i, NormedField (K i)]
  [∀ i, NormedAlgebra ℚ_[p] (K i)] [∀ i, FiniteDimensional ℚ_[p] (K i)] [∀ i, IsUltrametricDist (K i)]
  (e : ℂ →+* ℂ_[p]) (j : ∀ i, F →+* K i) (cx : ∀ i, Emb p (K i) → F →+* ℂ) (P Mx : Set (Pl F))

structure Places where
  pl : (F →+* ℂ) → Pl F
  v : ι → Pl F
  cmp : ∀ τ, Cmp (e.comp τ) (pl τ)
  compl : ∀ i, TateFactorsClassNumber.Lat.IsCompl p (v i) (j i)
  inj : Function.Injective v
  range : Set.range v = Mx
  hcx : ∀ i τ x, e (cx i τ x) = τ (j i x)
  uncurryInjective : Function.Injective (Sigma.uncurry cx)
  conto : ∀ i τ, pl τ = v i ↔ ∃ s, cx i s = τ
  sub : P ⊆ .range pl
  et : ∃ τ, pl τ ∉ P ∪ Mx
  po : ∃ τ, pl τ ∈ P \ Mx

def sel (v : Pl F) (z : F × F) : F := if v ∈ P then z.2 else z.1

namespace Places
variable {e j cx P Mx} (S : Places e j cx P Mx) {f : F × F → ℂ_[p]}

def N (y : F) : ℂ_[p] := ∏ τ with S.pl τ ∈ P \ Mx, e (τ y)

def IsMixedContinuous (f : F × F → ℂ_[p]) : Prop := IsCts (P ∪ Mx) (P \ Mx) (.range S.pl \ (P ∪ Mx)) f

def wt (k : (F →+* ℂ) → ℤ) (τ : F →+* ℂ) : ℤ := if S.pl τ ∈ P then 1 - k τ else k τ

variable {k : (F →+* ℂ) → ℤ} {a : (F →+* ℂ) → ℕ} {χ ε : ∀ i, K i →*₀ ℂ_[p]} {Ψ : ∀ i, K i → ℂ_[p]} {γ : Fˣ} {φ : F × UnitsAt P → ℂ}
  (h : S.IsMixedContinuous f) (ha : ∀ τ, S.pl τ ∉ Mx → (a τ : ℤ) = -S.wt k τ)
  (hε : ∀ i (U : Unif p (K i)) x (r : ℤ), ‖x‖ = ‖U.π‖ ^ r → ε i x = algChar 1 x / ((p : ℂ_[p]) ^ U.f) ^ r)
  (hΨ : ∀ i y, Ψ i y = if ‖y‖ = ‖j i (sel P (S.v i) (γ, γ.1⁻¹))‖ then algChar (fun τ => S.wt k (cx i τ)) y / χ i y else 0)
  (hγ : γ ∈ UnitsAt (.range S.pl \ Mx)) (sup : ∀ x, φ x ≠ 0 → ∀ v ∈ Set.range S.pl \ P, v.valuation F x.1 = 1)
  (eq : ∀ (x : F) (y : UnitsAt P), (∀ v ∈ Set.range S.pl \ P, v.valuation F x = 1) →
    e (φ (x, y)) * ∏ i, (if S.v i ∈ P then ε i (j i (γ * y.1)) / χ i (j i (γ * y.1)) else χ i (j i (γ * x))) =
      f (γ * x, γ * y.1) * ∏ τ, e (τ (sel P (S.pl τ) (x, y.1))) ^ k τ)
include h ha hε hΨ hγ sup eq

end Places
end ArtinSoluble.C.Zeta.Flip.MixedPlaces
