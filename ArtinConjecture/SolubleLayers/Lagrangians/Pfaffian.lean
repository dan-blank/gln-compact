import ArtinConjecture.SolubleLayers.Lagrangians.ExteriorAlgebra
import ArtinConjecture.SolubleLayers.Lagrangians.Identities
set_option linter.unusedSectionVars false
namespace ArtinSoluble.T
open Finset
variable {ι : Type} [LinearOrder ι] [Fintype ι] {R : Type} [CommRing R] {M M' : Matrix ι ι R}
local notation "lin" => ExteriorAlgebra.ι (M := ι → R) R

lemma IsAlt.sub (h : IsAlt M) (h' : IsAlt M') : IsAlt (M - M') :=
  ⟨fun i => by simp [h.1, h'.1], fun i j => by simp [h.2 i j, h'.2 i j]; ring⟩
def xx (i j : ι) : Subalgebra.center R (GrassmannAlgebra R ι) := ⟨gen i * gen j, Subalgebra.mem_center_iff.2 fun u => by
  induction u using ExteriorAlgebra.induction with
  | algebraMap r => exact Algebra.commutes _ _
  | ι v => rw [gen, gen, ← mul_assoc, lin_swap v, neg_mul, mul_assoc, lin_swap v]; simp [mul_assoc]
  | mul a b ha hb => exact (Commute.mul_left ha hb).eq
  | add a b ha hb => exact (Commute.add_left ha hb).eq⟩
lemma gen_mul_xx' (i j : ι) : (gen j * (gen i * gen j) : GrassmannAlgebra R ι) = 0 := by rw [gen_swap i j]; simp [← mul_assoc]
lemma exp_eq (M : Matrix ι ι R) :
    exp M = (∏ e : ι × ι with e.1 < e.2, (1 + M e.1 e.2 • xx e.1 e.2) : Subalgebra.center R (GrassmannAlgebra R ι)) := by
  rw [← prod_map_toList, SubmonoidClass.coe_list_prod, List.map_map]; rfl
@[simp] lemma exp_zero : exp (0 : Matrix ι ι R) = 1 := by simp [exp]
theorem exp_add (M M' : Matrix ι ι R) : exp (M + M') = exp M * exp M' := by
  rw [exp_eq, exp_eq, exp_eq, ← Subalgebra.coe_mul, ← prod_mul_distrib]
  refine congrArg _ (prod_congr rfl fun e _ => Subtype.ext ?_)
  simp [xx, mul_add, add_mul, mul_assoc, gen_mul_xx', add_smul, add_assoc]
@[simp] lemma exp_neg_mul (M : Matrix ι ι R) : exp (-M) * exp M = 1 := by simp [← exp_add]

@[simp] lemma coeff_exp_empty (M : Matrix ι ι R) : coeff (exp M) ∅ = 1 := by
  unfold exp; generalize Finset.toList _ = l
  induction l with
  | nil => simp
  | cons e l ih => rw [List.map_cons, List.prod_cons, coeff_mul_empty, ih]; simp [coeff_mul_empty, gen]
@[simp] lemma pfaffian_empty (M : Matrix ι ι R) : pf M ∅ = 1 := coeff_exp_empty M

end ArtinSoluble.T
