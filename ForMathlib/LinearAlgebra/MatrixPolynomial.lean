import ForMathlib.Compatibility02.Lemmas

open Polynomial

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

section Semiring

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

theorem aeval_mulVecLin (A : Matrix ι ι R) (p : R[X]) :
    aeval A.mulVecLin p = (aeval A p).mulVecLin :=
  aeval_algHom_apply toLinAlgEquiv' A p

variable [Algebra R S]

end Semiring

variable {K L : Type*} [Field K] [Field L] {A : Matrix ι ι K}

section

variable {R : Type*} [CommRing R] {A X : Matrix ι ι R} {W : Submodule R (ι → R)}

theorem mulVec_mem_of_mem_adjoin {O : Type*} [CommRing O] [Algebra O R]
    {W : Submodule O (ι → R)} {S}
    (mem : A ∈ Algebra.adjoin O S) (stable : ∀ X ∈ S, ∀ w ∈ W, X *ᵥ w ∈ W) : ∀ w ∈ W,
    A *ᵥ w ∈ W := by
  induction mem using Algebra.adjoin_induction with
  | mem x hx => exact stable x hx
  | algebraMap c => simpa [Algebra.algebraMap_eq_smul_one, smul_mulVec] using fun w => W.smul_mem c
  | add x y _ _ hx hy => exact fun w hw => add_mulVec x y w ▸ add_mem (hx w hw) (hy w hw)
  | mul x y _ _ hx hy => exact fun w hw => mulVec_mulVec w x y ▸ hx _ (hy w hw)

end

theorem aeval_mulVec_eq_eval_smul {S : Type*} [CommRing S] {A : Matrix ι ι S} {v : ι → S} {a : S}
    (eigen : A *ᵥ v = a • v) (p : S[X]) : aeval A p *ᵥ v = p.eval a • v := by
  simpa [aeval_mulVecLin] using Module.End.aeval_apply_of_mem_apply_eq_smul (f := A.mulVecLin) eigen

theorem mem_spectrum_iff_exists_mulVec_eq {a : K} :
    a ∈ spectrum K A ↔ ∃ v, v ≠ 0 ∧ A *ᵥ v = a • v := by
  rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum, Module.End.hasEigenvalue_iff,
    Submodule.ne_bot_iff]
  simp [and_comm]

end Matrix
