import GaussianModel.Foundations.Motives.GaloisMarks.MarkingAverages
import GaussianModel.Foundations.Motives.PolynomialValues.Defs

noncomputable section
namespace GaussianFoundations.Motives.Marks
open GaussianFoundations.Flag MeasureTheory Set Real Filter Topology
open Integers (PrimePlace placesOver window log_prime_pos prime_pos weight_pos)
open Rules (IsOpenProfile mass comass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {G : Type} [Group G] {M Ω ξ ℓ e δ ε : ℝ} {w : ℕ}

theorem Strips.profiles (A : Strips D G) (ξ f) (k : Fits w ℓ e) : A.C.Profiles fun g => A.strip ξ ℓ e (g * f) :=
  ⟨fun _ => A.isOpenProfile _ _ _ k.thick.le, fun _ => A.energy_ne_top _ _ k, fun a b => mul_right_cancel ((mem_of_constIndicatorProfile_pos a).2.symm.trans (mem_of_constIndicatorProfile_pos b).2)⟩

abbrev Strips.StripKernel (A : Strips D G) (w : ℕ) (Ω ξ : ℝ) (g : G) := A.K w ξ (Ω ^ 2)⁻¹ (Ω ^ 5)⁻¹ g

abbrev cop (G : Type) [Fintype G] (w : ℕ) : ℝ := co G w (((w : ℝ) ^ 5) ^ 2)⁻¹ (((w : ℝ) ^ 5) ^ 5)⁻¹

namespace Setup
variable (A : Setup D G)

def start (i : Bool) : ℝ := bif i then A.y else 0
def length (i : Bool) : ℝ := bif i then A.ι - A.y else A.x

theorem isMark (g) {B} (l : A.b ≤ B) : A.C.IsMark B (A.γ g • A.m) :=
  ⟨(Aut.lawSupportedIn_smul_iff ..).2 (A.markingLawSupportedInIcc.mono (Icc_subset_Icc (by simpa) l)), by simp [A.mean], fun τ => On.compl (A.on g τ) A.disjoint⟩

namespace BoundsData
variable {A}

theorem inv_le (k : A.BoundsData Ω) (n : ℕ) (p : n ≠ 0 := by norm_num) : 0 < (Ω ^ n)⁻¹ ∧ (Ω ^ n)⁻¹ ≤ 10000⁻¹ :=
  ⟨inv_pos.2 (k.pow n p).pos, inv_anti₀ (by norm_num) (k.pow n p).big⟩

variable (h : A.BoundsData w)
include h

theorem fits (k : A.BoundsData Ω) : Fits w (Ω ^ 2)⁻¹ (Ω ^ 5)⁻¹ :=
  ⟨(k.inv_le 2).1, by linarith [k.inv_le 2], (k.inv_le 5).1, by linarith [k.inv_le 5, h.big]⟩

theorem fits_length (i) : Fits w (A.length i) A.ι⁻¹ := by
  have := A.cut
  refine ⟨?_, ?_, inv_pos.2 A.ι_pos, (inv_le_iff_one_le_mul₀ A.ι_pos).2 (by linarith [h.b, A.one_le])⟩ <;> cases i <;> simp [length] <;> linarith

variable [Fintype G]

@[reducible] def background : Background A.C w where
  I := Bool × G
  bound := 8 * A.b
  ψ i := A.strip (-(A.start i.1 + A.length i.1)) (A.length i.1) A.ι⁻¹ i.2
  mark i := A.γ i.2 • A.m
  height := 0
  bound_pos := by linarith [A.one_le]
  profiles := ⟨fun _ => A.isOpenProfile _ _ _ (inv_pos.2 A.ι_pos).le, fun i => A.energy_ne_top _ _ (h.fits_length i.1), fun {i j z} a b => by
    obtain ⟨a, c⟩ := mem_of_constIndicatorProfile_pos a; obtain ⟨b, d⟩ := mem_of_constIndicatorProfile_pos b
    refine Prod.ext ?_ (c.symm.trans d)
    have := A.cut
    revert a b; cases i.1 <;> cases j.1 <;> simp [start, length] <;> intros <;> linarith⟩
  isMark i := A.isMark _ (by linarith [A.one_le])
  ht_mark i τ := neutral_iff_le.1 ((Aut.neutral_smul _).2 (A.neutral τ))
  wide := by
    simp only [Fintype.sum_prod_type, A.sum_mass _ _ (h.fits_length _).pos.le]
    have : A.ι⁻¹ * A.len ≤ 1 := inv_mul_le_one_of_le₀ A.len_mem.2 A.ι_pos.le
    simp [length, len] at this ⊢; nlinarith [h.b_le, A.b_pos]

theorem free {φ : A.Z → ℝ} (k : ∀ z, 0 < φ z → 0 ≤ A.Z.pos z + A.t ∨ A.Z.pos z + A.t ∈ Icc (-A.y) (-A.x) ∨ A.Z.pos z + A.t ≤ -1) :
    h.background.Free φ := fun i z z' a b e => by
  have a := (mem_of_constIndicatorProfile_pos a).1; have b := k z' b; have := A.cut
  revert a; cases i.1 <;> simp only [start, length, Bool.cond_true, Bool.cond_false, mem_Ioo, mem_Icc] at * <;> grind

end BoundsData
end Setup
end GaussianFoundations.Motives.Marks
