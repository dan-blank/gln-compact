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

section P93
def ball {σ : Type} (r : ℝ) : Set (Chars p σ) := {χ | ∀ i, ‖coord χ i‖ ≤ r}

end P93

end
end ArtinGalois.DeRhamFamilies
