import ArtinConjecture.SolubleLayers.BoundaryPoints.CocycleAlgebra.CosetValues
import ArtinConjecture.SolubleLayers.Algebra.Density.SahLemma
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.MatrixRepresentation
namespace ArtinSoluble.D
open Matrix Polar
variable {G ν R R' : Type} [Group G] [Fintype ν] [DecidableEq ν] [CommRing R] [CommRing R']

structure Frame (G : Type) [Group G] where
  H : Subgroup G
  [normal : H.Normal]
  θ : G →* G
  σ : G
  θ_mem : ∀ h ∈ H, θ h ∈ H
  θ_surj : Set.SurjOn θ H H
  central : ∀ g, σ * g * σ⁻¹ * g⁻¹ ∈ H
attribute [instance] Frame.normal

def Z1 (ρ : MatRep G ν R) (M : Type) [AddCommGroup M] [Module R M] : Submodule R (G → ν → M) where
  carrier := {a | ∀ g h, a (g * h) = a g + ρ.tensor M g (a h)}
  zero_mem' _ _ := by simp [-MatRep.tensor_apply]
  add_mem' a b g h := by simp only [Pi.add_apply, a g h, b g h, map_add]; abel
  smul_mem' r _ a g h := by simp [a g h, -MatRep.tensor_apply]

def comp (ℓ : ν → R) {M : Type} [AddCommGroup M] [Module R M] : (ν → M) →ₗ[R] M where
  toFun x := ∑ i, ℓ i • x i
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' r _ := by simp [Finset.smul_sum, smul_comm r]

theorem span_map_eq_top {ι : Type} {ρ : ι → Matrix ν ν R} (h : Submodule.span R (Set.range ρ) = ⊤) (f : R →+* R') :
    Submodule.span R' (Set.range fun g => (ρ g).map f) = ⊤ := by
  have key : ∀ T ∈ Submodule.span R (Set.range ρ), T.map f ∈ Submodule.span R' (Set.range fun g => (ρ g).map f) := by
    intro T hT
    induction hT using Submodule.span_induction with
    | mem _ h => obtain ⟨g, rfl⟩ := h; exact Submodule.subset_span ⟨g, rfl⟩
    | zero => simp
    | add _ _ _ _ a b => rw [Matrix.map_add _ f.map_add]; exact add_mem a b
    | smul r T _ a => rw [show (r • T).map f = f r • T.map f by ext; simp]; exact Submodule.smul_mem _ _ a
  refine eq_top_iff.2 fun T _ => ?_
  rw [matrix_eq_sum_single T]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  simpa using Submodule.smul_mem _ (T i j) (key (single i j 1) (h ▸ trivial))

namespace Frame
variable (Φ : Frame G)

structure Scalar (ρ : MatRep G ν R) (ζ ζ' : R) : Prop where
  triv : ∀ h ∈ Φ.H, ρ h = 1
  σ : ρ Φ.σ = ζ • 1
  θσ : ρ (Φ.θ Φ.σ) = ζ' • 1
  mul : ζ * ζ' = 1
  unit : IsUnit (ζ - ζ')
  span : Submodule.span R (Set.range ρ) = ⊤

namespace Scalar
variable {Φ} {ρ ρ' : MatRep G ν R} {ζ ζ' : R} (s : Φ.Scalar ρ ζ ζ') {ℓ e : ν → R}
include s

theorem map (f : R →+* R') : Φ.Scalar (ρ.map f) (f ζ) (f ζ') where
  triv h hh := by simp [s.triv h hh]
  σ := by simp [s.σ, smul_one_eq_diagonal]
  θσ := by simp [s.θσ, smul_one_eq_diagonal]
  mul := by simpa using congrArg f s.mul
  unit := by simpa using s.unit.map f
  span := span_map_eq_top s.span f

theorem twist {χ : G →* Rˣ} (hH : ∀ h ∈ Φ.H, χ h = 1) (h1 : χ Φ.σ = 1) (h2 : χ (Φ.θ Φ.σ) = 1) :
    Φ.Scalar (ρ.twist χ) ζ ζ' where
  triv h hh := by simp [s.triv h hh, hH h hh]
  σ := by simp [s.σ, h1]
  θσ := by simp [s.θσ, h2]
  mul := s.mul
  unit := s.unit
  span := by
    rw [eq_top_iff, ← s.span, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact (Submodule.smul_mem_iff' _ (χ g)).1 (Submodule.subset_span ⟨g, rfl⟩)

theorem dual : Φ.Scalar ρ.dual ζ' ζ := by
  have key : ∀ g (a b : R), a * b = 1 → ρ g = a • 1 → ρ.dual g = b • 1 := fun g a b hab h => by
    have : b • (ρ g⁻¹ * ρ g) = b • 1 := by rw [← map_mul]; simp
    rw [h, mul_smul_comm, smul_smul, mul_comm b, hab, one_smul, mul_one] at this
    simp [this]
  refine ⟨fun h hh => by simp [s.triv _ (inv_mem hh)], key _ _ _ s.mul s.σ,
    key _ _ _ (mul_comm ζ _ ▸ s.mul) s.θσ, mul_comm ζ _ ▸ s.mul, by simpa using s.unit.neg, eq_top_iff.2 fun T _ => ?_⟩
  have : Submodule.span R (Set.range ρ) ≤ (Submodule.span R (Set.range ρ.dual)).comap
      (transposeLinearEquiv ν ν R R).toLinearMap :=
    Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact Submodule.subset_span ⟨g⁻¹, by simp⟩)
  exact this (x := Tᵀ) (s.span ▸ trivial)

variable {a : G → ν → R}

end Scalar
end Frame
end ArtinSoluble.D
