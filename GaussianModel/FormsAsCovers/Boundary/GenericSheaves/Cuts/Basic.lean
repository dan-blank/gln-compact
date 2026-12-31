import GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Cuts.Defs
import GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Cuts.ConeSlices

noncomputable section

namespace FormsAsCovers.Boundary.Long.Cuts

open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods FormsAsCovers.Tests.Cox FormsAsCovers.Boundary.Flat Filter
open RamanujanBound.Descent (cone ext_cone)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r} [Module ℝ G] {P : Type} {R : Type} [Ring R] [BigLength R]

variable {K : Cox 𝔸 P} {D : P → ℝ} {X : 𝔸.Mod R} {W : Ground P}

theorem level (h : D ∈ K.nef.map K.ord ∧ -D ∈ K.nef.map K.ord) : Level K (Flat.eqn K D) := ⟨K.deg_mem h.1, by simpa [Flat.eqn] using K.deg_mem h.2⟩

variable [Algebra ℚ R] {n₀ : ℕ} {reg : RegularFrom 𝔸 n₀}

variable {β κ : P → ℝ}

end FormsAsCovers.Boundary.Long.Cuts
