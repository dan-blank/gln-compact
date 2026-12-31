import ArtinConjecture.GaloisFields.Statements.HidaSlices.LevelPoints
set_option autoImplicit false
open NumberField Filter Topology
open ArtinSoluble ArtinSoluble.Z ArtinGalois.Z
open ArtinGalois.Fam (CanP Datum ContainsBadPlacesAbove)
open ArtinGalois.Z (Under)
open ArtinGalois.HidaTowerFiniteness (DimPos NormFin SMOUnr)
open ArtinGalois.StrongMultiplicityOneWeights (SMOInf)
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.ReachedDataRamification
def TowImFin : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : ArtinSoluble.Z.Base p) (star : Bool) (Mx : Set QPlace)
  (G : ArtinGalois.Z.Geo B star Mx) (𝒯 : ArtinGalois.ZZ.Tower G) (W' W : Type) [CommGroup W'] [TopologicalSpace W'] [ArtinSoluble.IsFiniteZpModule p W']
  [CommGroup W] [TopologicalSpace W] [ArtinSoluble.IsFiniteZpModule p W] (ν : W' →ₜ* W) (Bc : Subring ℂ_[p]) (hB : ArtinGalois.Z.WittExtendedSubring G.O ≤ Bc)
  (e : ∀ j, ArtinSoluble.Iwasawa G.O W' →+* (𝒯.D j).R),
  ν.toMonoidHom.range.FiniteIndex →
  (∃ s : Finset ℂ_[p], (∀ t ∈ s, t ∈ Bc) ∧ ∀ x ∈ Bc, ∃ a : ℂ_[p] → ℂ_[p], (∀ t, a t ∈ ArtinGalois.Z.WittExtendedSubring G.O) ∧ x = ∑ t ∈ s, a t * t) →
  (∀ j, Function.Surjective (e j)) →
  (∀ j, RingHom.ker (e j) = ArtinSoluble.Iwasawa.augIdeal G.O {g : W' | ∃ h : W', g = h ^ p ^ j}) →
  (∀ j a, 𝒯.tr j (e (j + 1) a) = e j a) →
  (∀ j (o : G.O), e j (algebraMap G.O _ o) = algebraMap G.O (𝒯.D j).R o) →
  ∀ Φ : 𝒯.Lim →+* ArtinSoluble.Iwasawa Bc W,
    (∀ (U : OpenSubgroup W) (j : ℕ), (∀ g : W', ν (g ^ p ^ j) ∈ U) →
      ∃ T : ArtinGalois.Z.WittExtendedSubring G.O ⊗[G.O] (𝒯.D j).R →+* ArtinSoluble.Iwasawa.Level Bc U,
        (∀ (o : ArtinGalois.Z.WittExtendedSubring G.O) (g : W'), T (o ⊗ₜ e j (ArtinSoluble.Iwasawa.of G.O g)) =
          algebraMap Bc (ArtinSoluble.Iwasawa.Level Bc U) ⟨o, hB o.2⟩ * MonoidAlgebra.single ((ν g : W) : W ⧸ U.toSubgroup) 1) ∧
        ∀ a : 𝒯.Lim, ArtinSoluble.Iwasawa.proj U (Φ a) = T (a.1 j)) →
    Φ.Finite
def TowImFinD : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : ArtinSoluble.Z.Base p) (star : Bool) (Mx : Set QPlace)
  (G : ArtinGalois.Z.Geo B star Mx) (𝒯 : ArtinGalois.ZZ.Tower G) (O₀ W' W Δ : Type) [CommRing O₀] [CommGroup W'] [TopologicalSpace W']
  [ArtinSoluble.IsFiniteZpModule p W'] [CommGroup W] [TopologicalSpace W] [ArtinSoluble.IsFiniteZpModule p W] [CommGroup Δ] [Finite Δ]
  (κ₀ : O₀ ≃+* G.O) (ν : W' →ₜ* W) (Bc : Subring ℂ_[p]) (hB : ArtinGalois.Z.WittExtendedSubring G.O ≤ Bc) (δ : Δ →* Bcˣ)
  (e : ∀ j, MonoidAlgebra (ArtinSoluble.Iwasawa O₀ W') Δ →+* (𝒯.D j).R),
  ν.toMonoidHom.range.FiniteIndex →
  (∃ s : Finset ℂ_[p], (∀ t ∈ s, t ∈ Bc) ∧ ∀ x ∈ Bc, ∃ a : ℂ_[p] → ℂ_[p], (∀ t, a t ∈ ArtinGalois.Z.WittExtendedSubring G.O) ∧ x = ∑ t ∈ s, a t * t) →
  (∀ j, Function.Surjective (e j)) →
  (∀ j, RingHom.ker (e j) = Ideal.span ({x | ∃ h : W', x = algebraMap (ArtinSoluble.Iwasawa O₀ W') (MonoidAlgebra (ArtinSoluble.Iwasawa O₀ W') Δ) (ArtinSoluble.Iwasawa.of O₀ (h ^ p ^ j)) - 1} ∪
    {x | ∃ d : Δ, x = MonoidAlgebra.of (ArtinSoluble.Iwasawa O₀ W') Δ (d ^ p ^ j) - 1})) →
  (∀ j a, 𝒯.tr j (e (j + 1) a) = e j a) →
  (∀ j (o : O₀), e j (algebraMap (ArtinSoluble.Iwasawa O₀ W') (MonoidAlgebra (ArtinSoluble.Iwasawa O₀ W') Δ) (algebraMap O₀ _ o)) = algebraMap G.O (𝒯.D j).R (κ₀ o)) →
  (∃ n : ℕ, ∀ d : Δ, d ^ p ^ n = 1) →
  ∀ Φ : 𝒯.Lim →+* ArtinSoluble.Iwasawa Bc W,
    (∀ (U : OpenSubgroup W) (j : ℕ), (∀ g : W', ν (g ^ p ^ j) ∈ U) → (∀ d : Δ, δ (d ^ p ^ j) = 1) →
      ∃ T : ArtinGalois.Z.WittExtendedSubring G.O ⊗[G.O] (𝒯.D j).R →+* ArtinSoluble.Iwasawa.Level Bc U,
        (∀ (o : ArtinGalois.Z.WittExtendedSubring G.O) (g : W') (d : Δ), T (o ⊗ₜ e j (MonoidAlgebra.single d (ArtinSoluble.Iwasawa.of O₀ g))) =
          algebraMap Bc (ArtinSoluble.Iwasawa.Level Bc U) ⟨o, hB o.2⟩ * MonoidAlgebra.single ((ν g : W) : W ⧸ U.toSubgroup) (δ d : Bc)) ∧
        ∀ a : 𝒯.Lim, ArtinSoluble.Iwasawa.proj U (Φ a) = T (a.1 j)) →
    Φ.Finite
end ArtinGalois.ReachedDataRamification
