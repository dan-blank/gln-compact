import GaussianModel.FormsAsCovers.GenericFibre.TestFunctions.KoszulHomology
import GaussianModel.FormsAsCovers.GenericFibre.Descent.LipschitzEnvelope
import GaussianModel.FormsAsCovers.GenericFibre.Descent.SuperadditiveLowerBound
import GaussianModel.FormsAsCovers.Sheaf.Irregularity.Cones
import GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.GradedTests

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Test
open CategoryTheory Limits RamanujanBound Finset
open FormsAsCovers.Shear.Good (Short)
open NullSerreQuotient (Q out)

theorem _root_.FormsAsCovers.GenericFibreTheory.IsWild.neglect {M : Type*} [Category M] [Abelian M] [SemiLength M] {t : M → ℝ} {L} (h : IsWild t L) :
    IsWild (fun X : NullSerreQuotient M => t (out X)) L := by
  have near {X Y : NullSerreQuotient M} (φ : X ⟶ Y) : |t (out X) - t (out Y)| ≤ L * isoError φ := by
    obtain ⟨⟨X, rfl⟩, Y, rfl⟩ := And.intro (NullSerreQuotient.obj_surjective X) (NullSerreQuotient.obj_surjective Y)
    obtain ⟨Z, f, s, _, e⟩ := NullSerreQuotient.exists_rightFraction φ
    have z := isoError_of_isIso ((Q M).map s); have l := isoError_comp_le ((Q M).map s) φ
    rw [e, z, isoError_map, one_mul, zero_add] at l; rw [isoError_map, one_mul] at z
    rw [NullSerreQuotient.out_obj, NullSerreQuotient.out_obj, ← show t Z = t X by simpa [z, sub_eq_zero] using h.near s]
    exact (h.near f).trans (mul_le_mul_of_nonneg_left l h.1)
  have congr {X : NullSerreQuotient M} {Y} (e : X ≅ (Q M).obj Y) : t (out X) = t Y := by simpa [sub_eq_zero] using near e.hom
  have := preservesBinaryBiproducts_of_preservesBiproducts (Q M)
  refine ⟨h.1, fun {X Y Z} ⟨f, g, _, s⟩ => ?_, fun X Y => (congr ((Q M).mapBiprod (out X) (out Y)).symm).trans (h.sum ..), near⟩
  obtain ⟨Y, rfl⟩ := NullSerreQuotient.obj_surjective Y
  have := s.mono_f
  obtain ⟨A, i, _, e, k⟩ := NullSerreQuotient.exists_subobject f
  rw [congr e, congr (X := Z) (s.gIsCokernel.coconePointUniqueUpToIso (cokernelIsCokernel f) ≪≫ cokernel.mapIso f _ e (.refl _) (by simp [k]) ≪≫
    (PreservesCokernel.iso (Q M) i).symm)]
  exact h.super (.of_mono i)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} (𝔸 : Axes 𝒜 r) (g : G)
  {C : Type*} [Category C] [Abelian C] [SemiLength C] (b : ℕ) {L : ℝ} {t : GrMod 𝒜 C → ℝ} {X Y Z : GrMod 𝒜 C}

structure IsRowTest (L : ℝ) (t : GrMod 𝒜 C → ℝ) : Prop where
  nonneg : 0 ≤ L
  super {X Y Z : GrMod 𝒜 C} : Short X Y Z → t X + t Z ≤ t Y
  sub {X Y Z : GrMod 𝒜 C} : Short X Y Z → t Y ≤ t X + t Z + L * ∑ a ∈ Icc (-b : ℤ) b, (koszulHomologyLength 𝔸 g X a + koszulHomologyLength 𝔸 g Z a)
  sum (X Y : GrMod 𝒜 C) : t (X ⊞ Y) = t X + t Y
  near {X Y : GrMod 𝒜 C} (f : X ⟶ Y) : |t X - t Y| ≤ L * ∑ a ∈ Icc (-b : ℤ) b, isoError (f.app (deg 𝔸 g a))

variable (C) in
abbrev rowLength : SemiLength (GrMod 𝒜 C) where
  len X := ∑ a ∈ Icc (-b : ℤ) b, len (X.obj (deg 𝔸 g a))
  len_nonneg _ := sum_nonneg fun _ _ => len_nonneg _
  len_add T h := (sum_congr rfl fun a _ => isAdditive_len.comp (GrMod.eval 𝒜 C (deg 𝔸 g a)) T h).trans sum_add_distrib

variable {𝔸 g b}

omit [DecidableEq G] [AddSubgroupClass S B] [GradedRing 𝒜] in
theorem isoError_app (f : X ⟶ Y) (a) : isoError (f.app a) = len ((kernel f).obj a) + len ((cokernel f).obj a) :=
  (congrArg₂ (· + ·) (len_congr (PreservesKernel.iso (GrMod.eval 𝒜 C a) f)) (len_congr (PreservesCokernel.iso (GrMod.eval 𝒜 C a) f))).symm

theorem isoError_rows (f : X ⟶ Y) : letI := rowLength 𝔸 g C b; isoError f = ∑ a ∈ Icc (-b : ℤ) b, isoError (f.app (deg 𝔸 g a)) :=
  sum_add_distrib.symm.trans (sum_congr rfl fun _ _ => (isoError_app f _).symm)

namespace IsRowTest
variable (h : IsRowTest 𝔸 g b L t)
include h

theorem wild : letI := rowLength 𝔸 g C b; IsWild t L :=
  letI := rowLength 𝔸 g C b; ⟨h.1, h.super, h.sum, fun f => isoError_rows (𝔸 := 𝔸) f ▸ h.near f⟩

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
