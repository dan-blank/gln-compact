import GaussianModel.AllRanks.Complexes.Defs

namespace FormsAsCovers.Blur.Letters
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes ZeroObject

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} (𝔸 : Axes 𝒜 r) {R : Type} [Ring R] [BigLength R]

variable (𝒜 R) in
abbrev GradedModule₂ := GrMod 𝒜 (ModuleCat.{0} R)

def IsFinite (M : GradedModule₂ 𝒜 R) : Prop := ∀ a, elen (M.obj a) ≠ ⊤

variable {𝔸} in
structure IsTest (t : 𝔸.Mod R → ℝ) : Prop where
  additive : TriAdditive t
  bound (E) : |t E| ≤ ‖E‖

end FormsAsCovers.Blur.Letters
