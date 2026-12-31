import Mathlib
import AnabelianGeometry.Foundations.ProfiniteGroups.ProfiniteIntegers.ProfinitePowers

namespace PadicSections
namespace G

def IsProfiniteDegree {G : Type} [Group G] [TopologicalSpace G] (deg : G → ProfiniteInteger) : Prop :=
  ∀ n : ℕ+, (∀ g h : G, (deg (g * h)).1 n = (deg g).1 n + (deg h).1 n) ∧
    IsOpen {g : G | (deg g).1 n = 0}

def SameCyclicClassMod {G : Type} [Group G] (N : Subgroup G) [N.Normal] (x x' : G) : Prop :=
  ∃ c : G ⧸ N, Subgroup.zpowers (QuotientGroup.mk x' : G ⧸ N) =
    (Subgroup.zpowers (QuotientGroup.mk x : G ⧸ N)).map (MulAut.conj c).toMonoidHom

structure ProfiniteCorrespondenceDatum (G' G : Type) [Group G'] [TopologicalSpace G'] [Group G]
    [TopologicalSpace G] where
  deg' : G' → ProfiniteInteger
  deg : G → ProfiniteInteger
  CC : Set (G' × G)

variable {G' G : Type} [Group G'] [TopologicalSpace G'] [Group G] [TopologicalSpace G]

structure IsGoodCorrespondenceDatum (D : ProfiniteCorrespondenceDatum G' G) : Prop where
  prof' : IsTopologicalGroup G' ∧ CompactSpace G' ∧ TotallyDisconnectedSpace G'
  isProfinite₂ : IsTopologicalGroup G ∧ CompactSpace G ∧ TotallyDisconnectedSpace G
  deg'_deg : IsProfiniteDegree D.deg'
  deg_deg : IsProfiniteDegree D.deg
  deg_onto : ∀ a : ProfiniteInteger, ∃ g : G, D.deg g = a
  deg'_d0 : ∃ d0 : ℕ, 0 < d0 ∧ (∃ g : G', D.deg' g = ProfiniteInteger.ofNat d0) ∧
    (∀ a : ProfiniteInteger, ∃ g : G', D.deg' g = ProfiniteInteger.mul (ProfiniteInteger.ofNat d0) a) ∧
    ∀ g : G', ∃ a : ProfiniteInteger, D.deg' g = ProfiniteInteger.mul (ProfiniteInteger.ofNat d0) a
  deg'_dense : Dense {g : G' | ∃ m : ℕ, 0 < m ∧ D.deg' g = ProfiniteInteger.ofNat m}
  noTors : ∀ x : G, ∀ n : ℕ, 0 < n → x ^ n = 1 → x = 1
  closed : IsClosed D.CC
  onto : ∀ g : G', ∃ x : G, (g, x) ∈ D.CC
  conj' : ∀ g x (c : G'), (g, x) ∈ D.CC → (c * g * c⁻¹, x) ∈ D.CC
  conj : ∀ g x (c : G), (g, x) ∈ D.CC → (g, c * x * c⁻¹) ∈ D.CC
  pow : ∀ g x g₁ x₁ (a : ProfiniteInteger), (g, x) ∈ D.CC → IsProfinitePow g a g₁ → IsProfinitePow x a x₁ →
    (g₁, x₁) ∈ D.CC
  deg_eq : ∀ g x, (g, x) ∈ D.CC → D.deg x = D.deg' g
  one : ∀ x, ((1 : G'), x) ∈ D.CC → x = 1
  C1 : ∀ (N : Subgroup G) [N.Normal], IsOpen (N : Set G) →
    ∃ N'' : Subgroup G', IsOpenNormalSubgroup N'' ∧ ∀ g g' x x', g⁻¹ * g' ∈ N'' → (g, x) ∈ D.CC →
      (g', x') ∈ D.CC → SameCyclicClassMod N x x'

end G
end PadicSections
