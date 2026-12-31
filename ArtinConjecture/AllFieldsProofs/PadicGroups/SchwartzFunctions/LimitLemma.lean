import Mathlib
set_option autoImplicit false
open scoped Pointwise
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

variable {G : Type} [Group G] [TopologicalSpace G] {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

def Lim.IsSch (N T₀ : Subgroup G) (lam : T₀ →* Rˣ) (f : G → M) : Prop :=
  (∀ x, ∀ n ∈ N, f (x * n) = f x) ∧ (∀ x (τ : T₀), f (x * (τ : G)) = ((lam τ : Rˣ) : R) • f x) ∧
  IsLocallyConstant f ∧ ∃ C : Set G, IsCompact C ∧ ∀ x, f x ≠ 0 → x ∈ C * (N : Set G)

def Lim.ext (φ : G →₀ (G → M)) : G → M := φ.sum fun g v x => v (g⁻¹ * x)

def Lim.piece (J N : Subgroup G) (t h : G) (v : G → M) : G → M :=
  ((J : Set G) * (N : Set G)).indicator fun y => v (h * y * t⁻¹)

def Lim.up (J N : Subgroup G) (t : G) (S : Finset G) (φ : G →₀ (G → M)) : G →₀ (G → M) :=
  φ.sum fun g v => ∑ m ∈ S, Finsupp.single (g * (m * t)) (Lim.piece J N t (m * t) v)

end ArtinAllFieldsProofs.P3_11
