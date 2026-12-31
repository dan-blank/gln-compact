import ArtinConjecture.GaloisFields.Families.EigenSystemBounds.CharacterValueField
import ArtinConjecture.GaloisFields.Families.EigenSystemBounds.EigenSystemCount
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ComplexRankBound
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem rankAtPoint_comp_eval {L : Type} [Field L] (n : ℕ) (f : AbstractLevelHeckeAlgebra D c n →+* L) (rk : ℕ → ℕ) :
    rankAtPoint (f.comp (evN n)) rk = rk n := by
  have key : ∀ r, ((f.comp (evN n)) (ind {m | rk m = r}) = 1 ↔ r = rk n) := by
    intro r
    show f (@ite _ (n ∈ {m | rk m = r}) (Classical.propDecidable _) 1 0) = 1 ↔ _
    by_cases h : rk n = r
    · rw [if_pos (show n ∈ {m | rk m = r} from h)]; simp [h]
    · rw [if_neg (show n ∉ {m | rk m = r} from h)]; simp [Ne.symm h]
  unfold rankAtPoint
  rw [dif_pos ⟨rk n, (key _).2 rfl⟩]
  exact (Nat.find_eq_iff _).2 ⟨(key _).2 rfl, fun m hm h => (ne_of_lt hm) ((key m).1 h)⟩

theorem matrixAtPoint_comp_eval {L : Type} [Field L] (n : ℕ) (f : AbstractLevelHeckeAlgebra D c n →+* L) {rk rk' : ℕ → ℕ}
    (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) (a : Fin (rankAtPoint (f.comp (evN n)) rk'))
    (b : Fin (rankAtPoint (f.comp (evN n)) rk)) (a' : Fin (rk' n)) (b' : Fin (rk n)) (ha : a.val = a'.val) (hb : b.val = b'.val) :
    matrixFamilyAtPoint (f.comp (evN n)) M a b = f (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (M n a' b')) := by
  show f (if h : a.val < rk' n ∧ b.val < rk n then algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (M n ⟨a, h.1⟩ ⟨b, h.2⟩) else 0) = _
  rw [dif_pos ⟨ha ▸ a'.2, hb ▸ b'.2⟩]
  congr 3 <;> exact Fin.ext (by assumption)

def dL {L : Type} [Field L] (C : Cx D c H) (n : ℕ) (g : LevelWeightDiamondAlgebra D c n →+* L) :
    ∀ i, Matrix (Fin (C.rk n (i + 1))) (Fin (C.rk n i)) L := fun i => (C.d n i).map g

def aL {L : Type} [Field L] (C : Cx D c H) (n : ℕ) (g : LevelWeightDiamondAlgebra D c n →+* L) (i : ℕ) (t : AbstractLevelHeckeAlgebra D c n) :
    Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) L := (C.opT n t i).map g

variable {L : Type} [Field L] (C : Cx D c H) (n : ℕ) (g : LevelWeightDiamondAlgebra D c n →+* L)

theorem sub_mem_boundaries_of_chainHomotopic (i : ℕ) {u v : ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)} (h : ChainHomotopic (C.d n) u v) :
    ∀ x ∈ LinearMap.ker (dL C n g i).mulVecLin, (u i).map g *ᵥ x - (v i).map g *ᵥ x ∈ Bd (dL C n g) i := by
  intro x hx
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
  obtain ⟨k, h0, h1⟩ := h
  rw [← Matrix.sub_mulVec, ← Matrix.map_sub g (map_sub g)]
  cases i with
  | zero =>
    rw [h0, Matrix.map_mul, ← Matrix.mulVec_mulVec]
    have hx' : (C.d n 0).map g *ᵥ x = 0 := hx
    rw [hx', Matrix.mulVec_zero]; exact zero_mem _
  | succ i =>
    rw [h1 i, Matrix.map_add g (map_add g), Matrix.add_mulVec, Matrix.map_mul, Matrix.map_mul, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    have hx' : (C.d n (i + 1)).map g *ᵥ x = 0 := hx
    rw [hx', Matrix.mulVec_zero, add_zero]
    exact ⟨_, rfl⟩

end ArtinGaloisProofs.ComplexRankBound
