import AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.WeightVectors
import AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.RayCharacters.Statements

noncomputable section
namespace ProPGrothendieck.NumberFieldCase₂
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles Module Filter Matrix
open scoped Pointwise
section
variable {G X Y : Type} [Group G] (R : Type) [Field R] (ρ : G →* Equiv.Perm X) (σ : G →* Equiv.Perm Y)
variable {R}
variable [Fintype X]
def pp (A : Submodule R (X → R)) : Submodule R (X → R) := ⨅ u ∈ A, LinearMap.ker (dotProductBilin R R u)
end
section
variable (p : ℕ) [Fact p.Prime] {X Y : Type}
abbrev UnitsModPrimePow (r : ℕ) : Type := (ZMod (p ^ (r + 1)))ˣ
def ru (r : ℕ) : ℤ_[p]ˣ →* UnitsModPrimePow p r := Units.map (PadicInt.toZModPow (r + 1)).toMonoidHom
def UnitsReductionKernel (r : ℕ) : Subgroup (UnitsModPrimePow p r) := (ZMod.unitsMap (pow_dvd_pow p r.le_succ)).ker
variable {p} {R : Type} [Field R]
def bc (A : Submodule ℚ (X → ℚ)) : Submodule ℂ_[p] (X → ℂ_[p]) := Submodule.span _ ((fun m x => ((m x : ℚ) : ℂ_[p])) '' (A : Set (X → ℚ)))
variable (p) (Ω : Type) [Field Ω] [Algebra ℚ Ω]
abbrev RatGaloisGroup : Type := Ω ≃ₐ[ℚ] Ω
structure Fr where
  lg : ℂ_[p] → ℂ_[p]
  τ : Ω →+* ℂ_[p]
  w : Ideal (𝓞 Ω)
  c : RatGaloisGroup Ω
  a : (RatGaloisGroup Ω → ℂ_[p]) → (Ω →+* ℂ_[p]) → ℂ_[p]
  hl : IsPadicLogOnNormOne lg
  hw : IsPlaceOfEmbedding₃ τ w
  hc : IsComplexConjugationMap c
  ty : IsAdditiveCharacterType a
  rd : ∀ (F : IntermediateField ℚ Ω) [NumberField F] (ψ : (Ω ≃ₐ[F] Ω) →* Multiplicative ℂ_[p]) f, IsFiniteRankAdditiveMap F.fixingSubgroup f → (∀ g, (ψ g).toAdd = f (rs F g)) →
    ∃ (d : _) (b : (F →+* ℂ_[p]) → ℂ_[p]), Fd p ψ d ∧ (∀ x : 𝓞 F, IsNonzeroCoprimeIdeal p (Ideal.span {x}) → (om d (Ideal.span {x})).toAdd = ∑ s, b s * lg (s x)) ∧ ∀ t, a f t = b (t.comp (algebraMap F Ω))
variable {Ω}
variable {p} (Φ : Fr p Ω) (ρ : RatGaloisGroup Ω →* Equiv.Perm X) (σ : RatGaloisGroup Ω →* Equiv.Perm Y)
def Fr.D : Subgroup (RatGaloisGroup Ω) := MulAction.stabilizer _ Φ.w
def Fr.UnitLogarithmSpan : Submodule ℂ_[p] (X → ℂ_[p]) := Submodule.span _ {v | ∃ u : X → (𝓞 Ω)ˣ, (∀ g x, ((u (ρ g x) : 𝓞 Ω) : Ω) = g ((u x : 𝓞 Ω) : Ω)) ∧ v = fun x => Φ.lg (Φ.τ ((u x : 𝓞 Ω) : Ω))}
def IsEquivariantCharacterFamily (U : Subgroup (RatGaloisGroup Ω)) (f : RatGaloisGroup Ω → X → ℂ_[p]) : Prop := U.Normal ∧ IsOpen (U : Set (RatGaloisGroup Ω)) ∧ (∀ y, IsFiniteRankAdditiveMap U (f · y)) ∧ ∀ g, ∀ x ∈ U, ∀ y, f (g * x * g⁻¹) (ρ g y) = f x y
def Fr.wt (f : RatGaloisGroup Ω → X → ℂ_[p]) : X → ℂ_[p] := fun y => Φ.a (f · y) Φ.τ
def Fr.WeightsOfFamilies (A : Submodule ℚ (X → ℚ)) : Set (X → ℂ_[p]) := {v | ∃ U f, IsEquivariantCharacterFamily ρ U f ∧ (∀ x ∈ U ⊓ Φ.D, f x ∈ bc A) ∧ v = Φ.wt f}
def Fr.H (A : Submodule ℚ (X → ℚ)) : Submodule ℂ_[p] (X → ℂ_[p]) := Submodule.span _ (Φ.WeightsOfFamilies ρ A)
variable [Fintype X] [Fintype Y]
def Fr.C : Submodule ℂ_[p] (X → ℂ_[p]) := pp (Φ.UnitLogarithmSpan ρ)
end
end ProPGrothendieck.NumberFieldCase₂
