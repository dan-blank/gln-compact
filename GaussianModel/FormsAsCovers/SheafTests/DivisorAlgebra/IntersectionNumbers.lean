import GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.FormalSheaf
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Taylor

noncomputable section
namespace FormsAsCovers.Tests
open Grand Grand.GradedComplexes Grand.Variety Grand.Limit FormsAsCovers.Graph Filter Polynomial
open QuaternionForms (Rk)

theorem coeff_logPoly {n : ℕ} (h : 2 ≤ n) : (exists_logPoly n).choose.coeff 0 = 1 := by
  have z : (DualNumber.eps : DualNumber ℝ) ^ 2 = 0 := by simp [sq]
  have := (exists_logPoly n).choose_spec _ _ (pow_eq_zero_of_le h z)
  rw [← neg_sq] at z
  rw [nilLog_eq ⟨_, z⟩ (by simp [IsNilpotent.exp_eq_sum z, Finset.sum_range_succ, sub_eq_add_neg])] at this
  generalize (exists_logPoly n).choose = p at this
  rw [← X_mul_divX_add p, map_add, map_mul, aeval_X, aeval_C] at this
  simpa [TrivSqZeroExt.algebraMap_eq_inl] using congr(($this).snd).symm

theorem Sheaves.todd_const {P : Type} {T : Sheaves P} {Q : T.Ob → Prop} {u t c} (m : u ∈ T.Div) (q : ∀ M, Q M → Q (T.twist (-u) M)) (h : ∀ M, Q M → t M = c) (M) (k : Q M) :
    T.act (T.todd u) t M = c := by
  suffices ∀ p : ℝ[X], T.act (aeval (1 - T.shift (-u)) p) t M = p.coeff 0 * c by rw [todd, this, coeff_logPoly (by have := T.one_le; omega), one_mul]
  intro p
  induction p using Polynomial.induction_on generalizing M with
  | C a => simp [h M k, -AddMonoidAlgebra.coe_algebraMap]
  | add _ _ a b => simp [a M k, b M k, add_mul]
  | monomial n a ih =>
    rw [pow_succ', mul_left_comm, map_mul, map_mul, aeval_X, map_sub, map_one, Module.End.mul_apply, LinearMap.sub_apply, Pi.sub_apply, act_shift (neg_mem m),
      ih _ (q M k), Module.End.one_apply, ih M k]; simp

namespace Stage
variable {K P : Type} [GaussianFoundations.Laurent.OpField K] [Algebra ℚ K] {d : ℕ} [Meets d P] {u : P → ℝ} (m : u ∈ units P)

section
include m

theorem cl_poles : cl (u ⊔ 0) = cl (-u ⊔ 0) := sub_eq_zero.1 ((cl_parts u).symm.trans (Meets.cl_unit m))

theorem cl_poles_mul {f : P → ℝ} (h : IsDivisor f) (z : ∀ p, u p ≤ 0 → f p = 0) : cl (u ⊔ 0) * cl f = 0 :=
  cl_poles m ▸ cl_mul_cl ((IsDivisor.of_unit m).neg.max .zero) h fun p => (le_total 0 (u p)).imp (fun _ => by simpa) (z p)

end

section
variable {A : Set P} {Y : Space A} {B R : Type} [Ring B] {F : Filtration Y (d + 1) B} {H : Y.Convex} [Ring R] [RamanujanBound.BigLength R] (N : (F.axes H).Mod R)
  (Λ : Graph.Cycle P →ₗ[ℝ] ℝ)

def IsPower (g : Y.under H) : Prop := ∀ U : P → ℝ, IsDivisor U → g.1 = U ∘ Subtype.val → N.obj.chi g = Λ (cl U ^ d)

variable {N Λ}

end

variable {S : ℕ → Stage K P} (big : ∃ D Q, Near S D Q ∧ 0 < volume (D ⊔ 0)) {φ : ∀ n, (S n).E} (e : ∀ᶠ n in late, ((S n).val · (φ n)) = u) {A : Set P}
  (h : ∀ p, p ∈ A ↔ u p ≤ 0)

omit [Algebra ℚ K] in
include m e in
theorem unit_mem : (fun n => (S n).X.unit (φ n)) ∈ (tower S big).secOn A (u ·) := ⟨u, fun _ => le_rfl, (Tower.mem_sec (T := tower S big) (Q := fun n G => G (φ n))
  ⟨.of_unit m, fun n => ⟨{φ n}, by simp, rfl⟩, .of_eq e⟩).2 (.of_mem fun n => (S n).X.unit_mem fun _ => le_rfl)⟩

end Stage
end FormsAsCovers.Tests
