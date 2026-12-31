import ArtinConjecture.AllFields.RigidSpaces.Riesz.RankModuloIdeal
import ArtinConjecture.AllFields.Assembly.PrincipalSeries.ModelComparison
import ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
import ArtinConjecture.AllFields.Chains.ToCochainComplex
noncomputable section
namespace ArtinAllFields.GaloisLifts.Fn
open CategoryTheory
variable {Λ G : Type} [CommRing Λ] [Group G] (I : Ideal Λ) (D : Λ) {N : ℕ}

inductive Tower (M : Rep.{0} Λ G) : ℕ → ∀ V : Rep.{0} Λ G, (V ⟶ V) → Prop
  | thru {m} {V : Rep.{0} Λ G} {φ : V ⟶ V} (a : Fin m → (V ⟶ M)) (b : Fin m → (M ⟶ V)) : (∀ x, ∑ l, (b l).hom ((a l).hom x) = φ.hom x) → Tower M m V φ
  | coker {m} {V V' : Rep.{0} Λ G} {φ φ'} (f : V ⟶ V) (g : V ⟶ V') (r : V.V →ₗ[Λ] V.V) (s : V'.V →ₗ[Λ] V.V) : Tower M m V φ →
    (∀ x, r (f.hom x) = x) → (∀ y, g.hom (s y) = y) → (∀ x, f.hom (r x) + s (g.hom x) = x) → f ≫ φ = φ ≫ f → g ≫ φ' = φ ≫ g → Tower M (m + 1) V' φ'

def Step (m : ℕ) (V V' : Rep.{0} Λ G) : Prop := ∃ φ, Tower V m V' φ ∧ ∀ x, φ.hom x = D • x

def Near (V V' : Rep.{0} Λ G) : Prop := ∃ α : V.V ≃ₗ[Λ] V'.V, ∀ g x, α (V.ρ g x) - V'.ρ g (α x) ∈ I • (⊤ : Submodule Λ V'.V)

section
variable {F : Type} [NormedField F] (χ : Fin N → Fˣ →* Λˣ)

def Chart : Prop := ∃ (U : Subgroup Fˣ) (ϖ : Fˣ) (e : Loc.units F →* Polynomial Λ), Loc.IsDeep Λ U ∧ Loc.IsUniformizer ϖ ∧
  (∀ u k, (e u - 1).coeff k ∈ I) ∧ (∀ u : Loc.units F, u.1 ∈ U → e u = 1) ∧ (∀ i (u : Loc.units F), (χ i u.1 : Λ) = (e u).eval (χ i ϖ : Λ)) ∧
  Top.disc (fun i => (χ i ϖ : Λ)) ∣ D
end

open ArtinAllFields.Cx Ch
variable {p : ℕ} [Fact p.Prime] {K W : Type} [Field K] [NumberField K] [Algebra ℤ_[p] Λ] [AddCommGroup W] [Module Λ W] (X : Side p K) (S Q : Set (Pl K))
  (U : Subgroup (GA K N)) (δ : Fin N → (Af K)ˣ →* Λˣ) (π : Submodule Λ (GA K N → W))

theorem valid : (X.sys (coef S U π) .univ).Valid := X.valid_sys

abbrev cx : OperatorCalculus.Cx Λ := (valid X S U π).isDifferentialGraded₂.cx

end ArtinAllFields.GaloisLifts.Fn
