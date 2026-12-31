import ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.BlockUpperTriangular
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open Matrix

variable {G B : Type} [Group G] [CommRing B] {n c : ℕ}

def c3TriL (ρ : G →* Matrix (Fin (n + 1)) (Fin (n + 1)) B) : Prop := ∀ g (i k : Fin (n + 1)), i.1 ≤ c → c < k.1 → ρ g i k = 0

variable {ρ : G →* Matrix (Fin (n + 1)) (Fin (n + 1)) B} (h : c3TriL (c := c) ρ)
include h

def c3SubL : G →* Matrix (upperBlockIndex n c) (upperBlockIndex n c) B where
  toFun g := (ρ g).submatrix Subtype.val Subtype.val
  map_one' := by ext i k; simp [Matrix.one_apply, Subtype.ext_iff]
  map_mul' g g' := by
    ext i k
    simp only [map_mul, submatrix_apply, mul_apply]
    rw [c3_sum_split (c := c)]
    have : ∑ m : blockIndexLe n c, ρ g i.1 m.1 * ρ g' m.1 k.1 = 0 :=
      Finset.sum_eq_zero fun m _ => by rw [h g' m.1 k.1 m.2 k.2, mul_zero]
    rw [this, zero_add]

theorem lowerTriangular_subBlock_apply (g : G) (i k : upperBlockIndex n c) : c3SubL h g i k = ρ g i.1 k.1 := rfl
theorem c3_blockL_M (g : G) : ρ g * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B).submatrix id (Subtype.val : upperBlockIndex n c → _) =
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B).submatrix id (Subtype.val : upperBlockIndex n c → _) * c3SubL h g := by
  ext a b
  have l : (ρ g * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B).submatrix id (Subtype.val : upperBlockIndex n c → _)) a b = ρ g a b.1 := by
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [l, Matrix.mul_apply]
  by_cases ha : c < a.1
  · rw [Fintype.sum_eq_single ⟨a, ha⟩ fun m hm => by
      rw [submatrix_apply, id, Matrix.one_apply_ne (fun e => hm (Subtype.ext e.symm)), zero_mul]]
    change ρ g a b.1 = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B) a a * ρ g a b.1
    rw [Matrix.one_apply_eq, one_mul]
  · rw [Finset.sum_eq_zero fun m _ => by
      rw [submatrix_apply, id, Matrix.one_apply_ne (fun e => ha (by rw [e]; exact m.2)), zero_mul]]
    exact h g a b.1 (not_lt.1 ha) b.2

end ArtinAllFieldsProofs.KuranishiAtP

namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields ArtinAllFields.EF ArtinSoluble ArtinSoluble.CA IsLocalRing Gal

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K : Fld E} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {n c : ℕ}
  {S : K.Lev} {ρ : MatRep K.G (Fin (n + 1)) R}

theorem small_lowerTriangular_subBlock (h : c3TriL (c := c) ρ) (hs : MC.Small S ρ) : MC.Small S (c3SubL h) := by
  refine ⟨⟨hs.1.p_mem, fun i j => hs.1.cont i.1 j.1, fun g hg => ?_⟩, fun g i k => ?_, hs.3⟩
  · ext i k
    rw [lowerTriangular_subBlock_apply, hs.1.unr g hg, Matrix.one_apply, Matrix.one_apply]
    simp [Subtype.ext_iff]
  · have e : (c3SubL h g - 1) i k = (ρ g - 1) i.1 k.1 := by
      rw [Matrix.sub_apply, Matrix.sub_apply, lowerTriangular_subBlock_apply, Matrix.one_apply, Matrix.one_apply]
      simp [Subtype.ext_iff]
    rw [e]
    exact hs.2 g i.1 k.1

end ArtinAllFieldsProofs.KuranishiAtP
