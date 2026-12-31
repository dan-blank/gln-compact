import GaussianModel.FormsAsCovers.Boundary.NearlyFlatSheaves.StrictTransform
import GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.Defs

noncomputable section
namespace FormsAsCovers.Boundary.Flat
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods FormsAsCovers.Tests.Cox
open Big (on)

open Polynomial in
theorem logPoly_zero {n : ℕ} (l : 2 ≤ n) : (exists_logPoly n).choose.eval 0 = 1 := by
  have z : (DualNumber.eps : DualNumber ℝ) ^ 2 = 0 := by simp
  have e := (exists_logPoly n).choose_spec _ _ (pow_eq_zero_of_le l z)
  have x := congrArg IsNilpotent.exp e
  rw [(nilLog_spec (by simpa using ⟨2, z⟩)).2, IsNilpotent.exp_eq_sum (k := 2) (a := -(DualNumber.eps * _))
    (by ext <;> simp [sq]), ← X_mul_divX_add (exists_logPoly n).choose] at x
  simpa [Finset.sum_range_succ, coeff_zero_eq_eval_zero, TrivSqZeroExt.algebraMap_eq_inl] using (congrArg TrivSqZeroExt.snd x).symm

open Polynomial in
theorem act_todd {P : Type} {T : Sheaves P} {u t M x} (d : u ∈ T.Div) (h : ∀ k : ℕ, t (T.twist (k • -u) M) = x) : T.act (T.todd u) t M = x := by
  have (L : ℝ[X]) : ∀ k : ℕ, T.act (aeval (T.shift (-u)) L) t (T.twist (k • -u) M) = L.eval 1 * x := by
    induction L using Polynomial.induction_on with
    | C r => intro k; rw [aeval_C, AlgHom.commutes, eval_C, ← h k]; rfl
    | add _ _ a b => intro k; rw [map_add, map_add, eval_add, add_mul, ← a k, ← b k]; rfl
    | monomial _ _ a =>
      intro k
      rw [pow_succ, ← mul_assoc, eval_mul_X, mul_one, ← a (k + 1), map_mul, aeval_X, mul_comm, map_mul, succ_nsmul', T.twist_add (neg_mem d) (nsmul_mem (neg_mem d) k)]
      exact Sheaves.act_shift (neg_mem d)
  have := this ((exists_logPoly (2 * T.C)).choose.comp (1 - X)) 0
  rwa [aeval_comp, map_sub, map_one, aeval_X, zero_smul, T.twist_zero, eval_comp, eval_sub, eval_one, eval_X, sub_self,
    logPoly_zero (by simpa using T.one_le), one_mul] at this

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} [Module ℝ G] {P : Type} (K : Cox 𝔸 P) {u v : P → ℝ}

def eqn (u : P → ℝ) : Form 𝒜 := K.form (K.deg u)

def Acts (u : P → ℝ) : Prop := ∃ g, 0 ≤ K.ord g ∧ K.ord g = u

variable {K}

@[simp] theorem eqn_ord (g) : eqn K (K.ord g) = K.form g := by simp [eqn]

theorem Acts.add : Acts K u → Acts K v → Acts K (u + v) | ⟨g, p, e⟩, ⟨h, q, f⟩ => ⟨g + h, by simpa using add_nonneg p q, by simp [e, f]⟩

variable [NeZero r] {n₀ : ℕ} (reg : RegularFrom 𝔸 n₀)

variable {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {M : 𝔸.Large R} {g b : G} (pos : 0 ≤ K.ord g) (fin : isFin _ (on (K.form g) M))

end FormsAsCovers.Boundary.Flat
