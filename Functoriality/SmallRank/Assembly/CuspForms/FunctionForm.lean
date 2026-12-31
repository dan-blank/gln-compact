import Functoriality.SmallRank.Statements.CuspForms.Converses
import Functoriality.SmallRank.Assembly.CuspForms.VectorForm
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
open NumberField IsDedekindDomain Filter Matrix
open NumberField.InfinitePlace.Completion
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
namespace CuspFormClausesFromReps
open CuspFormVectorClauses
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
open Polynomial in
theorem eul (f : ℕ) (hf : 0 < f) (a : ℂ) : ((nthRoots f a).map fun b => 1 - C b * X ^ 1).prod = 1 - C a * X ^ f := by
  refine eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun x hx => ?_)
  have hx : x ≠ 0 := hx
  have e := congrArg (eval x⁻¹) (prod_nth f hf a)
  simp only [eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub, eval_X, eval_C, eval_pow,
    Set.mem_ofPred_eq, eval_one, eval_mul, pow_one] at e ⊢
  have : ((nthRoots f a).map fun b => 1 - b * x) = (nthRoots f a).map fun b => x * (x⁻¹ - b) :=
    Multiset.map_congr rfl fun b _ => by field_simp
  rw [this, Multiset.prod_map_mul, e, Multiset.map_const', Multiset.prod_replicate, card_nth, mul_sub, ← mul_pow,
    mul_inv_cancel₀ hx, one_pow, mul_comm]

variable {F : Type} [Field F] [NumberField F]
theorem lo [Algebra F K] {v : Pl F} {w : Pl K} : w.under (𝓞 F) = v ↔ w.asIdeal.LiesOver v.asIdeal :=
  ⟨fun e => ⟨(congrArg (·.asIdeal) e).symm⟩, fun e => HeightOneSpectrum.ext e.over.symm⟩

end CuspFormClausesFromReps
end RamanujanSelberg
