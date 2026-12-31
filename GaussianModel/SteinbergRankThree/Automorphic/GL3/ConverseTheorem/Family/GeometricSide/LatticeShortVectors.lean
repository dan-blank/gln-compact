import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.Defs
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup

noncomputable section
namespace AutomorphicGLn.Family.GeometricSide₂
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField MeasureTheory Filter Matrix Module

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}

section
variable {ρ ρ' : ℝ} {x y : Adele k}

theorem Small.mono (h : Small ρ x) (le : ρ ≤ ρ') : Small ρ' x := ⟨h.1, h.2.trans le⟩

theorem Small.mul (h : Small ρ x) (h' : Small ρ' y) : Small (ρ * ρ') (x * y) :=
  ⟨h.1.mul h'.1, norm_mul_le_of_le h.2 h'.2⟩

theorem Small.sum {f : Fin n → Adele k} (h : ∀ i, Small ρ (f i)) : Small (n * ρ) (∑ i, f i) :=
  ⟨.sum fun i _ => (h i).1, by simpa [Prod.fst_sum] using norm_sum_le_of_le Finset.univ fun i _ => (h i).2⟩

theorem Small.det {M : Matrix (Fin n) (Fin n) (Adele k)} {ρ : Fin n → ℝ} (h : ∀ i j, Small (ρ i) (M i j)) :
    Small (n.factorial * ∏ i, ρ i) M.det := by
  rw [← det_transpose, det_apply']
  refine ⟨.sum fun σ _ => (isInt_intCast _).mul (.prod fun i _ => (h _ _).1), ?_⟩
  rw [Prod.fst_sum]
  refine (norm_sum_le_of_le _ (n := fun _ => ∏ i, ρ i) fun σ _ => ?_).trans (by simp [Fintype.card_perm])
  have : ∏ i, ‖(M i (σ i)).1‖ ≤ ∏ i, ρ i := by gcongr with i; exact (h _ _).2
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simpa [e, Prod.fst_prod] using this

end

variable (k) in
def joinVec (e : r + s = n) : ((Fin r → k) × (Fin s → k)) ≃ₗ[k] Fin n → k :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ k k).symm.trans (LinearEquiv.funCongrLeft k k (split e).symm)

omit [NumberField k] in
@[simp] theorem joinVec_split (e : r + s = n) (x y i) : joinVec k e (x, y) (split e i) = Sum.elim x y i :=
  congrArg (Sum.elim x y) ((split e).symm_apply_apply i)

variable [IsImaginaryQuadratic k]

end AutomorphicGLn.Family.GeometricSide₂
