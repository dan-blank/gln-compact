import GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.Defs

namespace FormsAsCovers.Blur.Letters
open CategoryTheory RamanujanBound RamanujanBound.Axes RamanujanBound.Pairing
open scoped ENNReal

section
variable {R Z V : Type} [Ring R] [CommRing Z] [AddCommGroup V] [Module R V] [Module Z V] [SMulCommClass Z R V] {x y : Z} {u : V} {ε : ℝ≥0∞}

theorem length_map_add_length_inf_ker [BigLength R] {V' : Type} [AddCommGroup V'] [Module R V'] (f : V →ₗ[R] V') (A : Submodule R V) :
    moduleLength R (A.map f) + moduleLength R ↥(A ⊓ f.ker) = moduleLength R A := by
  rw [moduleLength_eq_ker_add_range (f.domRestrict A), LinearMap.range_domRestrict, add_comm, LinearMap.ker_domRestrict,
    moduleLength_congr (Submodule.equivSubtypeMap A _), Submodule.map_comap_subtype]

variable [Algebra ℚ R]

variable [BigLength R]

end

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} (𝔸 : Axes 𝒜 r) {R : Type} [Ring R] {M : GradedModule₂ 𝒜 R} {a b g : G}

def IsFree (g : G) : Prop := 𝔸.NoZero {z | z ∈ 𝒜 g ∧ ∀ y, Commute z y}

variable {𝔸} [Algebra ℚ R] [BigLength R]

end FormsAsCovers.Blur.Letters
