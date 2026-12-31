import GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.Defs
import GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.RightExactRanks

namespace FormsAsCovers.Blur.Letters
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes ZeroObject

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r e b : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] {L M N : GradedModule₂ 𝒜 R} {l : List (GradedModule₂ 𝒜 R)} {C η : ℝ}

variable [BigLength R] {t : 𝔸.Mod R → ℝ}

namespace IsFinite

theorem zero (z : IsZero M) : IsFinite M := fun a => by simp [elength_zero (GrMod.isZero_iff.1 z a)]

theorem ext_iff {T : ShortComplex (GradedModule₂ 𝒜 R)} (t : T.ShortExact) : IsFinite T.X₂ ↔ IsFinite T.X₁ ∧ IsFinite T.X₃ := by
  have e a : elen (T.X₂.obj a) = elen (T.X₁.obj a) + elen (T.X₃.obj a) := elength_add _ ((GrMod.shortExact_iff T).1 t a)
  simp [IsFinite, e, forall_and]

theorem biprod (m : IsFinite M) (n : IsFinite N) : IsFinite (M ⊞ N) := (ext_iff (ShortComplex.Splitting.ofHasBinaryBiproduct M N).shortExact).2 ⟨m, n⟩

end IsFinite

theorem IsTest.neg (h : IsTest t) : IsTest fun E => -t E := ⟨h.additive.map (-.id ℝ), fun E => (abs_neg _).trans_le (h.bound E)⟩

end FormsAsCovers.Blur.Letters
