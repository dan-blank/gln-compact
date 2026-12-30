import AbelianVarieties.ThetaFunctions.ThetaModels.Averaging
import AbelianVarieties.ThetaFunctions.ConjugateTorus.ConjugateTheta
import AbelianVarieties.ThetaFunctions.FieldEmbeddings.AlgebraicClosure

open Module Matrix AnalyticThetaSeries.K ThetaAlgebraization ConjugateThetaModels
open Five hiding Qb
open ThetaFieldEmbedding (Qb)
open scoped InnerProductSpace
noncomputable section
namespace ThetaUniformization

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : Fld} [NumberField M] {e : Qb →+* ℂ} {ε : ℚ → Qb}
section
variable (q : n ≃ n')

def rv (a : V n') : V n := (a.1 ∘ q, a.2 ∘ q)

def rq : RationalVectorPair n' →ₗ[ℚ] RationalVectorPair n where
  toFun a := (a.1 ∘ q, a.2 ∘ q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem rq_rq_symm (a : RationalVectorPair n) : rq q (rq q.symm a) = a := by ext <;> simp [rq]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem rq_mem_La {a : RationalVectorPair n'} (h : a ∈ IntegralVectors₂ n') : rq q a ∈ IntegralVectors₂ n :=
  ⟨fun i _ => h.1 (q i) trivial, fun i _ => h.2 (q i) trivial⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem sy_rq_rq (a b : RationalVectorPair n') : sy (rq q a) (rq q b) = sy a b :=
  congrArg₂ (· - ·) (comp_equiv_dotProduct_comp_equiv _ _ q) (comp_equiv_dotProduct_comp_equiv _ _ q)

omit [DecidableEq n] [DecidableEq n'] in
theorem submatrix_mulVec_comp (Ω : Matrix n' n' ℂ) (x : n' → ℂ) : Ω.submatrix q q *ᵥ (x ∘ q) = (Ω *ᵥ x) ∘ q := by
  rw [submatrix_mulVec_equiv]
  congr 2
  funext i
  simp

omit [DecidableEq n] [DecidableEq n'] in
theorem per_submatrix_rv (Ω : Matrix n' n' ℂ) (a : V n') : per (Ω.submatrix q q) (rv q a) = per Ω a ∘ q :=
  congrArg (· + cx a.2 ∘ q) (submatrix_mulVec_comp q Ω (cx a.1))

theorem sg_submatrix (h : InSiegelHalfSpace₂ Ω') : InSiegelHalfSpace₂ (Ω'.submatrix q q) :=
  ⟨h.1.submatrix q, h.2.submatrix q.injective⟩

end

end ThetaUniformization

end
