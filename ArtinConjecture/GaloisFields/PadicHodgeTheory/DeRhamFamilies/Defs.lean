import ArtinConjecture.SolubleLayers.PadicPeriods.Criterion
set_option autoImplicit false

open ArtinSoluble.P PadicHodge Filter
open scoped TensorProduct

namespace ArtinGalois.DeRhamFamilies
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section Coh
variable {U : Type} [AddCommGroup U] [Module (Qp p) U]

def Tri {n : ℕ} (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) U) (η : Fin n → Γ p → (Qp p)ˣ) : Prop :=
  ∃ b : Module.Basis (Fin n) (Qp p) U, ∀ g ∈ H,
    (LinearMap.toMatrix b b (ρ g)).BlockTriangular id ∧ ∀ i, LinearMap.toMatrix b b (ρ g) i i = η i g

def ext (ρ : Γ p → Module.End (Qp p) U) (c : Γ p → U) : Γ p → Module.End (Qp p) (U × Qp p) :=
  fun g => LinearMap.prod ((ρ g).comp (LinearMap.fst _ _ _) + (LinearMap.snd _ _ _).smulRight (c g))
    (LinearMap.snd _ _ _)

def WtAll (μ : Γ p → (Qp p)ˣ) (P : ℤ → Prop) : Prop := ∀ s, ∃ m : ℤ, P m ∧ wt μ s = m
end Coh

section Nodes7
def CrystallineExtensionPositiveWeights : Prop :=
  ∀ (f : ℕ) (H : Subgroup (Γ p)) (U : Type) [AddCommGroup U] [Module (Qp p) U] [FiniteDimensional (Qp p) U]
    (ρ : Γ p → Module.End (Qp p) U) (n : ℕ) (η : Fin n → Γ p → (Qp p)ˣ),
    0 < f → IsExt f H → IsRep H ρ → Tri H ρ η → IsCrys H ρ →
    (∀ i, Generic H (ofChar (η i))) → (∀ i, WtAll (η i) (0 < ·)) →
      ∀ c ∈ Z1 H ρ, IsCrys H (ext ρ c)

end Nodes7

section Sub
open Classical
variable {V : Type} [AddCommGroup V] [Module (Qp p) V]

def restr (W : Submodule (Qp p) V) (ρ : Γ p → Module.End (Qp p) V) : Γ p → Module.End (Qp p) W :=
  fun g => if h : ∀ x ∈ W, ρ g x ∈ W then (ρ g).restrict h else 0

def Stable (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) V) (W : Submodule (Qp p) V) : Prop :=
  ∀ g ∈ H, ∀ x ∈ W, ρ g x ∈ W
end Sub

section Std
variable {C : Type} [NormedField C] [NormedAlgebra (Qp p) C] {f N : ℕ} {A : Type} [CommRing A] [Algebra (Qp p) A]
  {B : Boundary p C} {D : Seed p f N} {ρ : Γ p → Matrix (Fin N) (Fin N) A}

def Grades {U : Type} [AddCommGroup U] [Module (Qp p) U] {σ : Type} [Fintype σ] (H : Subgroup (Γ p))
    (π : Γ p → σ → ℤ_[p]) (ℓ : σ → ℚ_[p]) (ρU : Γ p → Module.End (Qp p) U) (r : ℕ)
    (h : (Chars p σ → Γ p → U) → ZMod f → Fin r → MvPowerSeries σ B.F) (χ : Chars p σ)
    (g : ZMod f → GL (Fin r) B.F) (κ : ℕ → (Γ p → U) →ₗ[Qp p] ZMod f → Fin r → Qp p) : Prop :=
  (∀ᶠ n in atTop, IsGraded H (twist ρU (along π (B.θ ℓ n * χ))) n (κ n)) ∧
    ∀ c, IsFamily H π ρU c → ∀ ν i, B.Takes atTop (∑ j, g ν i j * ev (h c ν j) χ) fun n =>
      algebraMap _ C (κ n (c (B.θ ℓ n * χ)) ν i)

def rW (W : Submodule (Qp p) (Fin N → A)) (μ : Γ p → (Qp p)ˣ) : Γ p → Module.End (Qp p) W :=
  restr W (twist (ofMatrix ρ) μ)

def Std (t : Test B D ρ) (W : Submodule (Qp p) (Fin N → A)) : Prop :=
  ∀ h : (Chars p t.σ → Γ p → W) → ZMod f → Fin (t.L.H.index / f * Module.finrank (Qp p) W) →
      MvPowerSeries t.σ B.F,
    (∀ c ν i, Bdd (h c ν i)) →
    (∀ χ, ∃ g κ, Grades t.L.H (t.L.π t.L.w₀) t.L.ℓ (rW (ρ := ρ) W t.L.μ₀) _ h χ g κ) →
    ∀ τ, ∀ χ ∈ t.L.X τ, ∀ g κ, Grades t.L.H (t.L.π t.L.w₀) t.L.ℓ (rW (ρ := ρ) W t.L.μ₀) _ h χ g κ →
      ∀ᶠ n in ofType f t.τ₀ τ, ∀ c ∈ Z1 t.L.H (twist (rW (ρ := ρ) W t.L.μ₀) (along (t.L.π t.L.w₀) (B.θ t.L.ℓ n * χ))),
        κ n c t.τ₀ = 0 → t.y τ (B.θ t.L.ℓ n * χ) (fun g => (c g : Fin N → A)) = 0

end Std

section P93
def ball {σ : Type} (r : ℝ) : Set (Chars p σ) := {χ | ∀ i, ‖coord χ i‖ ≤ r}

end P93

end
end ArtinGalois.DeRhamFamilies
