import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Spherical.HorizontalStrips
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke.Action
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup

noncomputable section
namespace AutomorphicGLn.Family.Spherical
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField
open scoped Matrix

variable {k : Type} [Field k] [NumberField k] {n r s : ℕ} {v : Place k} {j : ℕ}
  {ψ : AddChar (Adele k) Circle} {W : G k n → ℂ}

def flip : Matrix (Fin n) (Fin n) (Adele k) := .of fun i j => if i.rev = j then 1 else 0

theorem flip_mul_flip : (flip * flip : Matrix (Fin n) (Fin n) (Adele k)) = 1 := Matrix.ext fun i j => by
  rw [Matrix.mul_apply, Fintype.sum_eq_single i.rev]
  · simp [flip, Matrix.one_apply]
  · intro a ha; simp [flip, ha.symm]

def longest : G k n := ⟨flip, flip, flip_mul_flip, flip_mul_flip⟩

def dual : G k n →* G k n := (MulAut.conj longest).toMonoidHom.comp invTranspose₃

def diag (v : Place k) (l : Fin n → ℤ) : G k n := torus fun i => unif v ^ l i

variable {N : ℕ}

def pad (d : Fin n → ℕ) (i : ℕ) : ℕ := if h : i < n then d ⟨i, h⟩ else 0

@[simp] theorem pad_val (d : Fin n → ℕ) (i : Fin n) : pad d i = d i := by simp [pad]

theorem mul_right (h : IsWhittakerAt v ψ W) (loc : IsLocal (some v) W) {κ : G k n} (hκ : HasOrder κ v 0) (g) : W (g * κ) = W g :=
  have a := agree_part (Set.mem_singleton (some v)) κ
  (loc _ _ (Agree.rfl.mul a.symm)).trans (h.fixed _ (mem_Cong_single.2 ⟨part_mem_At _ _, hκ.of_agree a⟩) g)

theorem continuous (h : IsWhittakerAt v ψ W) (loc : IsLocal (some v) W) : Continuous W := by
  have o : IsOpen {κ : G k n | HasOrder κ v 0} := by
    simp only [HasOrder, Set.ofPred_and, Set.ofPred_forall]
    exact (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      (isClopen_divides v 0).2.preimage (continuous_entry i j)).inter ((isClopen_val_eq v _).2.preimage Units.continuous_val.matrix_det)
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun g =>
    ⟨_, o.preimage (continuous_const_mul g⁻¹), by simpa using hasOrder_one v, fun a ha => ?_⟩)
  simpa using mul_right h loc ha g

end AutomorphicGLn.Family.Spherical
