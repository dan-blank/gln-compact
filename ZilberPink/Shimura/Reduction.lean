import ZilberPink.Shimura.Defs
import ZilberPink.Siegel.SizeStatements

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink
open Matrix Complex MvPolynomial
open SiegelZilberPink (Par Lev RkLe ent ex)
open LieLatticeDatum

namespace LieLatticeDatum
variable (D : LieLatticeDatum)
def spA (y : CoordVector D.n ℝ) : Set (CoordVector D.n ℝ) := orb (D.lev 3) (D.ws (D.mt y) y)
def SpecialComplexityLe (S : Set (CoordVector D.n ℝ)) (N : ℕ) : Prop := ∃ U y, D.Adm U y ∧ D.Den U N ∧ S = orb (D.lev 3) (D.ws U y)
def HasPointComplexity (y : CoordVector D.n ℝ) (N : ℕ) : Prop :=
  ∃ U, D.Adm U y ∧ (∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ D.mt y) ∧ D.Den U N
abbrev Spc := Special D.L D.y₀ (D.lev 3)
variable {D} (C : D.Canon)
def Canon.IsPointDefinedOver (k : IntermediateField ℚ ℂ) (y : CoordVector D.n ℝ) : Prop :=
  y ∈ D.X ∧ FiniteDimensional ℚ k ∧ C.ζ 3 ∈ k ∧ ∀ i j, C.θ 3 y i / C.θ 3 y j ∈ k
def Canon.House (k : IntermediateField ℚ ℂ) (y : CoordVector D.n ℝ) (η : ℝ) : Prop := 0 ≤ η ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i,
  s * C.θ 3 y i ∈ k ∧ IsIntegral ℤ (s * C.θ 3 y i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * C.θ 3 y i)‖ ≤ Real.exp η
end LieLatticeDatum
def ForAllBases₂ (P : ∀ (D : LieLatticeDatum) (_ : ℕ) (κ : Type) [Fintype κ], (CoordVector D.n ℝ → κ → ℂ) → Prop) : Prop :=
  ∀ (D : LieLatticeDatum) (M : ℕ) (κ : Type) [Fintype κ] θ 𝒯, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → P D M κ θ

def SubvarietyGenericStructure : Prop := ForAllBases₂ fun D M _ _ θ => ∀ W, SiegelZilberPink.F.Subvariety D.X (SiegelZilberPink.F.fm θ) W →
  ∃ (B : Set (CoordVector D.n ℝ)) (h : CoordVector D.n ℝ → ℂ) (U : RationalSubspace₃ D.n), B ⊆ W ∧ h ∈ SiegelZilberPink.F.fm θ ∧ (∃ y ∈ W, h y ≠ 0) ∧
    (∀ y ∈ W, h y ≠ 0 → y ∈ orb (D.lev M) B) ∧
    (∀ f f', D.Hol f → D.Hol f' → (∀ y ∈ B, f y * f' y = 0) → (∀ y ∈ B, f y = 0) ∨ ∀ y ∈ B, f' y = 0) ∧
    (∀ y ∈ B, D.Tight U y ∧ B ⊆ D.ws U y) ∧ ∀ x ∈ U, ∃ (m : ℕ) (c : Fin m → ℚ) (γ : Fin m → IntegralGL₃ D.n),
      (∀ i, γ i ∈ D.lev M ∧ ∀ y ∈ B, act (γ i) y ∈ B) ∧
        ad D.L ℚ x = ∑ i, c i • ((γ i).1.map (Int.cast : ℤ → ℚ) - 1)
def Real (D : LieLatticeDatum) {g : ℕ} (U : RationalSubspace₃ D.n) (ρ : CoordVector D.n ℚ →ₗ[ℚ] SiegelZilberPink.Mat g ℚ) (y : CoordVector D.n ℝ) (τ : SiegelZilberPink.Pt g) : Prop :=
  D.Tight U y ∧ τ ∈ SiegelZilberPink.siegel g ∧ Set.InjOn ρ U ∧ (∀ x ∈ U, SiegelZilberPink.IsSymplecticLie (ρ x) ∧ ∀ x' ∈ U,
    ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) ∧ ∃ r : CoordVector D.n ℝ →ₗ[ℝ] SiegelZilberPink.Mat g ℝ, (∀ x, r (cq x) = SiegelZilberPink.toR (ρ x)) ∧
      ∀ x ∈ rs U, SiegelZilberPink.cx τ * r x - r x * SiegelZilberPink.cx τ = (2 : ℝ) • r (ad D.L ℝ y *ᵥ x)
def SpecialProperty : Prop := ∀ (S : Sys) (D : LieLatticeDatum), SiegelZilberPink.F.Spec D.X ((S.C D).θ 3) D.Spc D.spA D.SpecialComplexityLe ((S.C D).ζ 3)
def OrbitProperty₂ : Prop := ∀ (D : LieLatticeDatum) (κ : Type) [Fintype κ] (θ : CoordVector D.n ℝ → κ → ℂ) 𝒯, D.Base 3 θ 𝒯 →
  SiegelZilberPink.F.Orbit D.X θ D.spA D.SpecialComplexityLe
def ST : Prop := (∀ D : LieLatticeDatum, ∃ (r : ℕ) (θ : CoordVector D.n ℝ → Fin r → ℂ), ∃ 𝒯, D.Base 3 θ 𝒯 ∧
  SiegelZilberPink.F.OptFinite D.X (SiegelZilberPink.F.fm θ) D.Spc) → ZilberPink
def EST (S : Sys) : Prop := ∀ D : LieLatticeDatum, ∃ c : ℕ, ∀ y k η, (S.C D).IsPointDefinedOver k y → (S.C D).House k y η →
  ∃ N, D.HasPointComplexity y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def PointHeightBound (S : Sys) : Prop := ∀ D : LieLatticeDatum, ∃ c : ℕ, ∀ y k N, (S.C D).IsPointDefinedOver k y → D.HasPointComplexity y N →
  (S.C D).House k y ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (U : RationalSubspace₃ D.n) (X : ℕ), U ≠ ⊥ ∧
    D.Tight U y ∧ U ≤ D.mt y ∧ D.Den U X ∧ (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c
def ExistsPointOfTightSubspace (S : Sys) : Prop := ∀ D : LieLatticeDatum, ∃ c : ℕ, ∀ y k U X, (S.C D).IsPointDefinedOver k y → D.Tight U y → U ≤ D.mt y → U ≠ ⊥ →
  D.Den U X → ∃ y₁ k₁, (S.C D).IsPointDefinedOver k₁ y₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (D.mt y₁) < Module.finrank ℚ (D.mt y) ∧ ∀ N₁, D.HasPointComplexity y₁ N₁ → ∃ N, D.HasPointComplexity y N ∧ N ≤ (X + N₁ + 2) ^ c
def RationalComplexityBound (S : Sys) : Prop := ∀ D : LieLatticeDatum, SiegelZilberPink.F.ComplexityBoundOver D.X ((S.C D).θ 3) D.spA D.SpecialComplexityLe ⊥
def ComplexityBoundOfHeightBound : Prop := ∀ S, EST S → PointHeightBound S → ExistsPointOfTightSubspace S → RationalComplexityBound S
theorem top (W : Sys → Prop) (t : SiegelZilberPink.F.FormalFinitenessTheorem) (sys : ∃ S, W S) (spec : SpecialProperty) (orb : OrbitProperty₂) (st : ST)
    (est : ∀ S, W S → EST S) (ht : ∀ S, W S → EST S → PointHeightBound S) (lt : ∀ S, ExistsPointOfTightSubspace S) (cx : ComplexityBoundOfHeightBound) : ZilberPink := by
  obtain ⟨S, w⟩ := sys
  refine st fun D => ?_
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  exact ⟨_, _, _, b, t _ _ _ _ _ _ _ _ _ b.model (spec S D) (cx S (est S w) (ht S w (est S w)) (lt S) D) (orb D _ _ _ b)⟩

end ShimuraZilberPink
