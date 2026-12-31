import Mathlib
import AnabelianGeometry.Foundations.GaloisCohomology.CrossedHomomorphisms.Defs

namespace PadicSections
namespace G

def InducedCosetFunctions (G : Type) [Group G] (N : Subgroup G) (B : Type) : Type := G ⧸ N → B

namespace InducedCosetFunctions
variable {G : Type} [Group G] {N : Subgroup G} {B : Type} [AddCommGroup B]

instance instAddCommGroup : AddCommGroup (InducedCosetFunctions G N B) := Pi.addCommGroup

instance instTopologicalSpace : TopologicalSpace (InducedCosetFunctions G N B) := ⊥

instance instDiscreteTopology : DiscreteTopology (InducedCosetFunctions G N B) := ⟨rfl⟩

instance instDistribMulAction : DistribMulAction G (InducedCosetFunctions G N B) where
  smul g φ := fun y => φ (g⁻¹ • y)
  one_smul φ := by funext y; show φ ((1 : G)⁻¹ • y) = φ y; simp
  mul_smul g h φ := by funext y; show φ ((g * h)⁻¹ • y) = φ (h⁻¹ • g⁻¹ • y); rw [mul_inv_rev, mul_smul]
  smul_zero g := rfl
  smul_add g φ ψ := rfl

theorem smul_apply (g : G) (φ : InducedCosetFunctions G N B) (y : G ⧸ N) : (g • φ) y = φ (g⁻¹ • y) := rfl

end InducedCosetFunctions

open Classical in
noncomputable def inducedFiberSum {G : Type} [Group G] {N'' N : Subgroup G} (_h : N'' ≤ N) {B : Type}
    [AddCommGroup B] (φ : InducedCosetFunctions G N'' B) : InducedCosetFunctions G N B :=
  fun y => ∑ᶠ z : G ⧸ N'', if (QuotientGroup.mk (Quotient.out z) : G ⧸ N) = y then φ z else 0

end G
end PadicSections
