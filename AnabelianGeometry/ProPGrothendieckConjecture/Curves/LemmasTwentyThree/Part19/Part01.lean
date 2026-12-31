import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part40
import ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Subgroup
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup)
open ProPGrothendieck.CurveTowers.T.B (mem_Lk_iff isOpen_Lk)
open AbsoluteGrothendieck.L0 (Qb)
open Polynomial in
theorem norm_one_sub_primitiveRoot_pow_totient {p s : ℕ} [hp : Fact p.Prime] {ζ : Qb p} (h : IsPrimitiveRoot ζ (p ^ (s + 1))) : ‖1 - ζ‖ ^ (p ^ (s + 1)).totient = ‖(p : Qb p)‖ := by
  have n0 := pow_pos hp.1.pos (s + 1)
  have : NeZero (p ^ (s + 1)) := ⟨n0.ne'⟩
  have le : ∀ {a b : Qb p}, IsPrimitiveRoot a (p ^ (s + 1)) → IsPrimitiveRoot b (p ^ (s + 1)) → ‖1 - b‖ ≤ ‖1 - a‖ := fun {a b} u v => by
    obtain ⟨i, -, rfl⟩ := u.eq_pow_of_pow_eq_one v.pow_eq_one
    exact i.rec (by simp) fun i ih => (congrArg norm (by rw [pow_succ]; ring)).trans_le ((IsUltrametricDist.norm_add_le_max (1 - a) (a * (1 - a ^ i))).trans (max_le le_rfl (by rwa [norm_mul, (u.isOfFinOrder n0.ne').norm_eq_one, one_mul])))
  rw [← eval_one_cyclotomic_prime_pow (R := Qb p) s, cyclotomic_eq_prod_X_sub_primitiveRoots h, eval_prod, norm_prod, ← h.card_primitiveRoots, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun a m => by simpa using (le ((mem_primitiveRoots n0).1 m) h).antisymm (le h ((mem_primitiveRoots n0).1 m))
end ProPGrothendieck.CurveTowers.W
