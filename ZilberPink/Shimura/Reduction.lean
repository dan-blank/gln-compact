import ZilberPink.Shimura.Defs
import ZilberPink.Siegel.SizeStatements

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink
open Matrix Complex MvPolynomial
open SiegelZilberPink (Par Lev RkLe ent ex)
open LieLatticeDatum

def ForAllBases₂ (P : ∀ (D : LieLatticeDatum) (_ : ℕ) (κ : Type) [Fintype κ], (CoordVector D.n ℝ → κ → ℂ) → Prop) : Prop :=
  ∀ (D : LieLatticeDatum) (M : ℕ) (κ : Type) [Fintype κ] θ 𝒯, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → P D M κ θ

def SubvarietyGenericStructure : Prop := ForAllBases₂ fun D M _ _ θ => ∀ W, SiegelZilberPink.F.Subvariety D.X (SiegelZilberPink.F.fm θ) W →
  ∃ (B : Set (CoordVector D.n ℝ)) (h : CoordVector D.n ℝ → ℂ) (U : RationalSubspace₃ D.n), B ⊆ W ∧ h ∈ SiegelZilberPink.F.fm θ ∧ (∃ y ∈ W, h y ≠ 0) ∧
    (∀ y ∈ W, h y ≠ 0 → y ∈ orb (D.lev M) B) ∧
    (∀ f f', D.Hol f → D.Hol f' → (∀ y ∈ B, f y * f' y = 0) → (∀ y ∈ B, f y = 0) ∨ ∀ y ∈ B, f' y = 0) ∧
    (∀ y ∈ B, D.Tight U y ∧ B ⊆ D.ws U y) ∧ ∀ x ∈ U, ∃ (m : ℕ) (c : Fin m → ℚ) (γ : Fin m → IntegralGL₃ D.n),
      (∀ i, γ i ∈ D.lev M ∧ ∀ y ∈ B, act (γ i) y ∈ B) ∧
        ad D.L ℚ x = ∑ i, c i • ((γ i).1.map (Int.cast : ℤ → ℚ) - 1)
end ShimuraZilberPink
