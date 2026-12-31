import ForMathlib.LinearAlgebra.Determinant.MaximalDeterminantBasis
import ForMathlib.LinearAlgebra.MatrixPolynomial
import ForMathlib.LinearAlgebra.Rank.Basic

open Polynomial Module.End

namespace Matrix

variable {K ι τ : Type*} [Field K] [Fintype ι] [DecidableEq ι] {T M M' : Matrix ι ι K} {S : Set K}
  {f : K → K} {a : K} {v : ι → K}

def IsDiagonalizable (T : Matrix ι ι K) (S : Set K := .univ) : Prop :=
  ⨆ a ∈ S, eigenspace T.mulVecLin a = ⊤

omit [DecidableEq ι] in
theorem IsDiagonalizable.iSup_eigenspace_eq_top (hT : T.IsDiagonalizable S) :
    ⨆ a, eigenspace T.mulVecLin a = ⊤ :=
  top_unique (hT.ge.trans (iSup₂_le_iSup _ _))

omit [DecidableEq ι] in
@[elab_as_elim]
theorem IsDiagonalizable.induction (hT : T.IsDiagonalizable S) {motive : (ι → K) → Prop}
    (v : ι → K) (zero : motive 0) (eigen : ∀ (a : K) v, v ≠ 0 → T *ᵥ v = a • v → motive v)
    (add : ∀ v w, motive v → motive w → motive (v + w)) : motive v := by
  refine Submodule.iSup_induction _ (motive := motive) (hT.iSup_eigenspace_eq_top.ge trivial)
    (fun a v hv ↦ ?_) zero add
  obtain rfl | ne := eq_or_ne v 0
  · exact zero
  · exact eigen a v ne (mem_eigenspace_iff.1 hv)

theorem IsDiagonalizable.ext (hT : T.IsDiagonalizable S)
    (agree : ∀ a ∈ spectrum K T, ∀ v, T *ᵥ v = a • v → M *ᵥ v = M' *ᵥ v) : M = M' := by
  refine ext_iff_mulVec.2 fun v ↦ ?_
  induction v using hT.induction with
  | zero => simp
  | eigen a v ne hv => exact agree a (mem_spectrum_iff_exists_mulVec_eq.2 ⟨v, ne, hv⟩) v hv
  | add v w hv hw => rw [mulVec_add, mulVec_add, hv, hw]

theorem IsDiagonalizable.isSemisimple (hT : T.IsDiagonalizable S) : IsSemisimple T.mulVecLin := by
  let p := Lagrange.nodal T.finite_spectrum.toFinset id
  have kills : aeval T p = 0 := hT.ext fun a ha v hv ↦ by
    have root : p.eval a = 0 := Lagrange.eval_nodal_at_node (v := id) (by simpa)
    simp [aeval_mulVec_eq_eval_smul hv, root]
  exact isSemisimple_of_squarefree_aeval_eq_zero (p := p)
    (separable_prod_X_sub_C_iff'.2 (Set.injOn_id _)).squarefree (by simp [aeval_mulVecLin, kills])

end Matrix
