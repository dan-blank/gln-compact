import GaussianModel.FormsAsCovers.GenericFibre.TestFunctions.KoszulHomology
import GaussianModel.FormsAsCovers.GenericFibre.Descent.Defs
import GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.Defs
import GaussianModel.FormsAsCovers.GenericFibre.Descent.SuperadditiveLowerBound
import GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.Rounding
import GaussianModel.AllRanks.Complexes.Main
import GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.GradedTests
import GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.ProjectiveSpaceAndLines
import GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.GradedTests

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Test
open CategoryTheory Limits RamanujanBound Finset
open FormsAsCovers.Shear.Good (Short)
open NullSerreQuotient (Q out)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} (𝔸 : Axes 𝒜 r) (g : G)
  {C : Type*} [Category C] [Abelian C] [SemiLength C] (b : ℕ) {L : ℝ} {t : GrMod 𝒜 C → ℝ} {X Y Z : GrMod 𝒜 C}

structure IsRowTest (L : ℝ) (t : GrMod 𝒜 C → ℝ) : Prop where
  nonneg : 0 ≤ L
  super {X Y Z : GrMod 𝒜 C} : Short X Y Z → t X + t Z ≤ t Y
  sub {X Y Z : GrMod 𝒜 C} : Short X Y Z → t Y ≤ t X + t Z + L * ∑ a ∈ Icc (-b : ℤ) b, (koszulHomologyLength 𝔸 g X a + koszulHomologyLength 𝔸 g Z a)
  sum (X Y : GrMod 𝒜 C) : t (X ⊞ Y) = t X + t Y
  near {X Y : GrMod 𝒜 C} (f : X ⟶ Y) : |t X - t Y| ≤ L * ∑ a ∈ Icc (-b : ℤ) b, isoError (f.app (deg 𝔸 g a))

variable {𝔸 g b}

namespace IsRowTest
variable (h : IsRowTest 𝔸 g b L t)
include h

theorem congr (f : X ⟶ Y) (i : ∀ a ∈ Icc (-b : ℤ) b, IsIso (f.app (deg 𝔸 g a))) : t X = t Y := by
  simpa [sum_eq_zero fun a m => @isoError_of_isIso _ _ _ _ _ _ _ (i a m), sub_eq_zero] using h.near f

theorem add {T : ShortComplex (GrMod 𝒜 C)} (ex : ∀ a ∈ Icc (-b : ℤ) (b + 2), (T.map (GrMod.eval 𝒜 C (deg 𝔸 g a))).ShortExact)
    (z : ∀ a ∈ Icc (-b : ℤ) b, koszulHomologyLength 𝔸 g T.X₁ a = 0 ∧ koszulHomologyLength 𝔸 g T.X₃ a = 0) : t T.X₂ = t T.X₁ + t T.X₃ := by
  have s := shortExact_cokernel (kernel.ι T.g)
  have iso (a : ℤ) (m : -b ≤ a ∧ a ≤ b + 2) : IsIso ((GrMod.eval 𝒜 C (deg 𝔸 g a)).map (kernel.lift _ _ T.zero)) ∧
      IsIso ((GrMod.eval 𝒜 C (deg 𝔸 g a)).map (Abelian.factorThruCoimage T.g)) := by
    replace ex := ex a (mem_Icc.2 m)
    let F := GrMod.eval 𝒜 C (deg 𝔸 g a)
    have := ex.mono_f; have : Mono (F.map T.f) := ex.mono_f; have : Epi (F.map T.g) := ex.epi_g
    have := epi_of_epi_fac ((F.map_comp ..).symm.trans (congrArg F.map (Abelian.coimage.fac T.g)))
    have i : IsIso (F.map (Abelian.factorThruCoimage T.g)) := isIso_of_mono_of_epi _
    have k := (F.map_comp ..).symm.trans (congrArg F.map (kernel.lift_ι _ _ T.zero))
    obtain ⟨l, e : l ≫ F.map T.f = _⟩ := ex.exact.lift' (F.map (kernel.ι T.g)) ((F.map_comp ..).symm.trans (by rw [kernel.condition, F.map_zero]))
    exact ⟨⟨l, (cancel_mono (F.map T.f)).1 (by rw [Category.assoc, e, k]; simp), (cancel_mono (F.map (kernel.ι T.g))).1 (by rw [Category.assoc, k, e]; simp)⟩, i⟩
  rw [h.congr (kernel.lift _ _ T.zero) fun a m => (iso a (by grind)).1, ← h.congr (Abelian.factorThruCoimage T.g) fun a m => (iso a (by grind)).2]
  refine le_antisymm ((h.sub ⟨_, _, _, s⟩).trans_eq ?_) (h.super ⟨_, _, _, s⟩)
  rw [sum_eq_zero fun a m => ?_, mul_zero, add_zero]
  rw [← koszulHomologyLength_congr (a := a) (kernel.lift _ _ T.zero) fun n k => (iso n (by grind)).1,
    koszulHomologyLength_congr (a := a) (Abelian.factorThruCoimage T.g) fun n k => (iso n (by grind)).2]; simp [z a m]

end IsRowTest

end FormsAsCovers.GenericFibreTheory.Test
