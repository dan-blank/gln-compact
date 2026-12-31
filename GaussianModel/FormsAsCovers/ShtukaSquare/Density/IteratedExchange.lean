import GaussianModel.FormsAsCovers.ShtukaSquare.Density.NearlyVanishing

noncomputable section

namespace FormsAsCovers.Blur.Dense
open GaussianFoundations.Laurent QuaternionForms Filter Topology Grand.Variety
open Set hiding mul_union
open Submodule (span subset_span)
open scoped Pointwise

variable {K F I : Type} [OpField K] [OpField F] [Consts K F] {θ ε : ℝ} {S : Set Site}

variable (K F I) in
structure Graded where
  l : Filter I
  κ : I → ℝ
  Γ : ℕ → I → Set F
  finite (t q) : (Γ t q).Finite
  sites : Set Site
  countable : sites.Countable
  stays (t) : Stays sites (Γ t)
  sec : ℝ → Set (I → F)
  mono : Monotone sec
  one_mem : 1 ∈ sec 0
  mul_mem {a b s t} : s ∈ sec a → t ∈ sec b → s * t ∈ sec (a + b)
  copy_mem (g : 𝔖) {a s} : s ∈ sec a → g • s ∈ sec a
  smul {a t : ℕ} {s} : 0 < t → s ∈ sec a → Lies sitesᶜ s → Inside K l κ (only s * Γ t) (Γ (a + t))
  ι : Type
  [fintype : Fintype ι]
  u : ι → I → F
  u_mem (j) : u j ∈ sec 1
  fixed (j) (g : 𝔖) : g • u j = u j
  generate {m : ℕ} : 0 < m → Inside K l κ (Γ (8 * m)) fun q => ⋃ j, (only (u j ^ (8 * m)) * Γ m) q

attribute [instance] Graded.fintype

def tolerance : ℝ := 26244⁻¹ ^ 2

variable {X : Graded K F I}

theorem Graded.inside (X : Graded K F I) {s t : ℕ} (p : 0 < s) (l : s ≤ t) : Inside K X.l X.κ (X.Γ s) (X.Γ t) := by
  simpa [only_one, l] using X.smul (a := t - s) p (X.mono (Nat.cast_nonneg _) X.one_mem) (.of_fixed smul_one)

variable (X) in
structure Pairs extends Places F I where
  h : ℝ
  nonneg : 0 ≤ h
  sec_poles {a s} : 0 ≤ a → s ∈ X.sec a → toPlaces.Low (-(h * a)) 0 s
  pad_poles (t : ℕ) : toPlaces.Faint (-(h * t)) 0 fun q => span Kᵐᵒᵖ (X.Γ t q)
  Size : ℕ → Set F → Prop
  size_one (a) : Size a 1
  size_mul {a b A B} : Size a A → Size b B → (∀ x ∈ A, ∀ y ∈ B, x ⫫ y) → Size (a + b) (A * B)
  size_copy (g : 𝔖) {a A} : Size a A → Size a ((g • ·) '' A)
  finite {a A} : Size a A → A.Finite
  integral {a A} : Size a A → toPlaces.Faint 0 0 fun _ => A

namespace Pairs
variable (𝓩 : Pairs X)

structure NearCongruenceData (θ ε : ℝ) where
  τ : I → F
  σ : X.ι → I → F
  a : X.ι → F
  unit : IsUnit τ
  τ_mem : τ ∈ X.sec (1 / 8)
  σ_mem (j) : σ j ∈ X.sec (1 / 8)
  size : 𝓩.Size 1 (insert 1 (range a))
  low (j) : 𝓩.Low θ ε (X.u j * τ - (fun _ => a j) * σ j)

variable {𝓩} [Countable I]

variable (X) in
def products (S : Set Site) (B : Set F) (d : ℝ) : AddSubgroup (I → F) := .closure {x | ∃ b ∈ B, ∃ s ∈ X.sec d, Lies Sᶜ s ∧ (fun _ => b) * s = x}

variable (𝒯 : 𝓩.NearCongruenceData θ tolerance) (θ0 : 0 < θ) (poles : 64 * 𝓩.h ≤ θ)
include 𝒯 θ0 poles

end Pairs
end FormsAsCovers.Blur.Dense
