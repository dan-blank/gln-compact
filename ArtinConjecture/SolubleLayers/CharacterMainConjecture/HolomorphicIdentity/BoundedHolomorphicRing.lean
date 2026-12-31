import ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.IntegralUnits
import ArtinConjecture.SolubleLayers.PadicPeriods.Holomorphic
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ZetaForm.Frames
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Places
noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity
open Filter Lines
open PadicHodge (Qp Γ epsL)
open scoped SpreadingBranches

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T : Set (Place p)} {F : Z.Flip B} {τ : GQ}
  {χ η : Z.Twist K} {σ : Type} [Fintype σ] {γ : Z.Coords K σ} {N : Set (Place p)}
open Topology P.Disc

variable (N T) in
def nice (X : Set (Z.Twist K)) : Subalgebra (𝕌 p) (Z.Twist K → 𝕌 p) where
  carrier := {y | Nice N T X y}
  algebraMap_mem' c := ⟨fun _ _ _ _ _ _ => (P.hol (𝕌 p) _).algebraMap_mem c, fun _ _ σ _ _ _ => (boundedSeriesFunctions p σ).algebraMap_mem c⟩
  add_mem' a b := ⟨fun χ h σ _ γ u => (P.hol (𝕌 p) _).add_mem (a.1 χ h σ γ u) (b.1 χ h σ γ u), fun χ h σ _ γ u => (boundedSeriesFunctions p σ).add_mem (a.2 χ h σ γ u) (b.2 χ h σ γ u)⟩
  mul_mem' a b := ⟨fun χ h σ _ γ u => (P.hol (𝕌 p) _).mul_mem (a.1 χ h σ γ u) (b.1 χ h σ γ u), fun χ h σ _ γ u => (boundedSeriesFunctions p σ).mul_mem (a.2 χ h σ γ u) (b.2 χ h σ γ u)⟩

variable (F τ T) in
def hyper (χ : Z.Twist K) : Set (Z.Twist K) := {ψ | IsPt T ψ ∧ ∀ g ∈ both F τ, B.wt ψ g = B.wt χ g}

variable {𝒞 : Z.Coeffs B} {A : Type} [CommRing A] {X : Z.Family B K A} {k : GQ → Finset ℤ} {a : GQ → ℤ} (Θ : Z.Flipped X 𝒞 F k) {y : A →+* 𝒞.C}
  (hy : 𝒞.emb.comp y ∈ X.pts)
include hy

variable (hT : IsLevel K T) (h0 : X.S₀ ⊆ T)
include hT h0

end ArtinSoluble.C.Mix.HolomorphicIdentity
