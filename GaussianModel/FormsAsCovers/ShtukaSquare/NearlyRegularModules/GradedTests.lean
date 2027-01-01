import GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.Defs

namespace FormsAsCovers.Blur.Letters
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes ZeroObject

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r e b : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] {L M N : GradedModule₂ 𝒜 R} {l : List (GradedModule₂ 𝒜 R)} {C η : ℝ}

variable [BigLength R] {t : 𝔸.Mod R → ℝ}

namespace IsFinite

theorem zero (z : IsZero M) : IsFinite M := fun a => by simp [elength_zero (GrMod.isZero_iff.1 z a)]

end IsFinite

end FormsAsCovers.Blur.Letters
