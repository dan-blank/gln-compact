import ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.ExactSequenceMultiplicativity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open Matrix

variable {G B : Type} [Group G] [CommRing B] {n : ℕ} (c : ℕ)

abbrev blockIndexLe (n c : ℕ) : Type := {i : Fin (n + 1) // i.1 ≤ c}
abbrev upperBlockIndex (n c : ℕ) : Type := {i : Fin (n + 1) // c < i.1}

variable {c}
def IsBlockUpperTriangularRep (ρ : G →* Matrix (Fin (n + 1)) (Fin (n + 1)) B) : Prop := ∀ g (i k : Fin (n + 1)), k.1 ≤ c → c < i.1 → ρ g i k = 0

theorem c3_sum_split (f : Fin (n + 1) → B) : ∑ m, f m = ∑ m : blockIndexLe n c, f m + ∑ m : upperBlockIndex n c, f m := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun m : Fin (n + 1) => m.1 ≤ c) f]
  congr 1
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun m => not_le) _ _ fun _ => rfl

variable {ρ : G →* Matrix (Fin (n + 1)) (Fin (n + 1)) B} (h : IsBlockUpperTriangularRep (c := c) ρ)
include h

def topLeftBlockRep : G →* Matrix (blockIndexLe n c) (blockIndexLe n c) B where
  toFun g := (ρ g).submatrix Subtype.val Subtype.val
  map_one' := by ext i k; simp [Matrix.one_apply, Subtype.ext_iff]
  map_mul' g g' := by
    ext i k
    simp only [map_mul, submatrix_apply, mul_apply]
    rw [c3_sum_split (c := c)]
    have : ∑ m : upperBlockIndex n c, ρ g i.1 m.1 * ρ g' m.1 k.1 = 0 :=
      Finset.sum_eq_zero fun m _ => by rw [h g' m.1 k.1 k.2 m.2, mul_zero]
    rw [this, add_zero]

def c3Quot : G →* Matrix (upperBlockIndex n c) (upperBlockIndex n c) B where
  toFun g := (ρ g).submatrix Subtype.val Subtype.val
  map_one' := by ext i k; simp [Matrix.one_apply, Subtype.ext_iff]
  map_mul' g g' := by
    ext i k
    simp only [map_mul, submatrix_apply, mul_apply]
    rw [c3_sum_split (c := c)]
    have : ∑ m : blockIndexLe n c, ρ g i.1 m.1 * ρ g' m.1 k.1 = 0 :=
      Finset.sum_eq_zero fun m _ => by rw [h g i.1 m.1 m.2 i.2, zero_mul]
    rw [this, zero_add]
theorem c3_block_N (g : G) : c3Quot h g * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B).submatrix (Subtype.val : upperBlockIndex n c → _) id =
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B).submatrix (Subtype.val : upperBlockIndex n c → _) id * ρ g := by
  ext a b
  have r : ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B).submatrix (Subtype.val : upperBlockIndex n c → _) id * ρ g) a b = ρ g a.1 b := by
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [r, Matrix.mul_apply]
  by_cases hb : c < b.1
  · rw [Fintype.sum_eq_single ⟨b, hb⟩ fun m hm => by
      rw [submatrix_apply, id, Matrix.one_apply_ne (fun e => hm (Subtype.ext e)), mul_zero]]
    change ρ g a.1 b * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B) b b = ρ g a.1 b
    rw [Matrix.one_apply_eq, mul_one]
  · rw [Finset.sum_eq_zero fun m _ => by
      rw [submatrix_apply, id, Matrix.one_apply_ne (fun e => hb (by rw [← e]; exact m.2)), mul_zero]]
    exact (h g a.1 b (not_lt.1 hb) a.2).symm
theorem c3_quot_apply (g : G) (i k : upperBlockIndex n c) : c3Quot h g i k = ρ g i.1 k.1 := rfl
end ArtinAllFieldsProofs.KuranishiAtP

namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields ArtinAllFields.EF ArtinSoluble ArtinSoluble.CA IsLocalRing Gal

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K : Fld E} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {n c : ℕ}
  {S : K.Lev} {ρ : MatRep K.G (Fin (n + 1)) R}

theorem c3_small_quot (h : IsBlockUpperTriangularRep (c := c) ρ) (hs : MC.Small S ρ) : MC.Small S (c3Quot h) := by
  refine ⟨⟨hs.1.p_mem, fun i j => hs.1.cont i.1 j.1, fun g hg => ?_⟩, fun g i k => ?_, hs.3⟩
  · ext i k
    rw [c3_quot_apply, hs.1.unr g hg, Matrix.one_apply, Matrix.one_apply]
    simp [Subtype.ext_iff]
  · have e : (c3Quot h g - 1) i k = (ρ g - 1) i.1 k.1 := by
      rw [Matrix.sub_apply, Matrix.sub_apply, c3_quot_apply, Matrix.one_apply, Matrix.one_apply]
      simp [Subtype.ext_iff]
    rw [e]
    exact hs.2 g i.1 k.1

end ArtinAllFieldsProofs.KuranishiAtP
