import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part07
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part09
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.R
open ProPGrothendieck.CurveTowers.R
open AbsoluteGrothendieck.L0 (Qb)
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
theorem pow_prime_pow_mul_eq_self₃ {x : Qb p} {n : ℕ} (h : x ^ p ^ n = x) (i : ℕ) : x ^ p ^ (n * i) = x := by
  induction i with
  | zero => simp
  | succ i k => rw [mul_add_one, pow_add, pow_mul, k, h]
theorem te_mul₃ {a b : Qb p} (h : PadicElementCondition a) (k : PadicElementCondition b) : PadicElementCondition (a * b) :=
  let ⟨i, i0, h⟩ := h; let ⟨j, j0, k⟩ := k; ⟨i * j, mul_ne_zero i0 j0, (mul_pow a b _).trans (congrArg₂ (· * ·) (pow_prime_pow_mul_eq_self₃ h j) (mul_comm j i ▸ pow_prime_pow_mul_eq_self₃ k i))⟩
theorem exists_te_vg_add_sub {a b : Qb p} (h : PadicElementCondition a) (k : PadicElementCondition b) : ∃ s, PadicElementCondition s ∧ ValuationAtLeast₂ (a + b - s) 1 := by
  obtain ⟨s, t, l⟩ : ∃ s, PadicElementCondition s ∧ ‖a + b - s‖ < 1 := by
    rcases (cl_0.1 (cl_add (cl_te' h) (cl_te' k))).eq_or_lt with e | e
    · obtain ⟨N, s, x, y, z⟩ := AbsoluteGenusZero.exists_teichmuller_rootOfUnity_near e
      exact ⟨s, padicElementCondition_of_pow_eq_one x y, z⟩
    · exact ⟨0, ⟨1, one_ne_zero, by simp [hp.out.ne_zero]⟩, by simpa⟩
  refine ⟨s, t, ?_⟩
  have u := Vg_add_pow_pow_sub (cl_te' h) (cl_te' k)
  have v := Vg_add_pow_pow_sub (cl_te' t) (cl_0.2 l.le)
  obtain ⟨i, i0, h⟩ := h
  obtain ⟨j, j0, k⟩ := k
  obtain ⟨n, n0, t⟩ := t
  have w := cl_sub (v (i * (j * n))) (u (i * (j * n)))
  rw [pow_prime_pow_mul_eq_self₃ h, mul_left_comm, pow_prime_pow_mul_eq_self₃ k, ← mul_assoc, mul_comm _ n, pow_prime_pow_mul_eq_self₃ t, add_sub_cancel, mul_zero, add_zero] at w
  obtain z | z := eq_or_ne (a + b - s) 0
  · exact z ▸ cl_z 1
  refine le_of_eq_of_le (norm_eq_of_norm_sub_lt_norm₃ ?_).symm w
  rw [show ∀ x y : Qb p, x - s - y - (x - a - b) - (a + b - s) = -y by intros; ring, norm_neg, norm_pow]
  exact pow_lt_self_of_lt_one₀ (norm_pos_iff.2 z) l (Nat.one_lt_pow (by positivity) hp.out.one_lt)
theorem exists_te_vg_mul_sub {γ : ℝ} (g0 : 0 ≤ γ) {x y : Qb p} (u : ∃ t, PadicElementCondition t ∧ ValuationAtLeast₂ (x - t) γ) (v : ∃ t, PadicElementCondition t ∧ ValuationAtLeast₂ (y - t) γ) : ∃ t, PadicElementCondition t ∧ ValuationAtLeast₂ (x * y - t) γ := by
  obtain ⟨a, h, u⟩ := u
  obtain ⟨b, k, v⟩ := v
  have := cl_add (cl_mono (cl_mul u (cl_add (cl_mono v g0) (cl_te' k))) (add_zero γ).ge) (cl_mono (cl_mul (cl_te' h) v) (zero_add γ).ge)
  rw [show (x - a) * (y - b + b) + a * (y - b) = x * y - a * b by ring] at this
  exact Exists.intro (a * b) (And.intro (te_mul₃ h k) this)
variable (p) in
def nearRootOfUnityOrZero {γ : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1) : Subsemiring (Qb p) where
  carrier := {x | ∃ t, PadicElementCondition t ∧ ValuationAtLeast₂ (x - t) γ}
  one_mem' := ⟨1, ⟨1, one_ne_zero, one_pow _⟩, by simpa using cl_z γ⟩
  zero_mem' := ⟨0, ⟨1, one_ne_zero, by simp [hp.out.ne_zero]⟩, by simpa using cl_z γ⟩
  add_mem' := fun ⟨a, h, u⟩ ⟨b, k, v⟩ => (exists_te_vg_add_sub h k).imp fun s o => ⟨o.1, by
    convert cl_add (cl_add u v) (cl_mono o.2 g1) using 1
    ring⟩
  mul_mem' := exists_te_vg_mul_sub g0
theorem coeff_mul_mem_subsemiring {S : Subsemiring (Qb p)} {f g : (Qb p)[X]} (h : ∀ i, f.coeff i ∈ S) (k : ∀ i, g.coeff i ∈ S) (i : ℕ) : (f * g).coeff i ∈ S := coeff_mul f g i ▸ sum_mem fun _ _ => mul_mem (h _) (k _)
theorem coeff_pow_mem_subsemiring {S : Subsemiring (Qb p)} {f : (Qb p)[X]} (h : ∀ i, f.coeff i ∈ S) (n : ℕ) : ∀ i, (f ^ n).coeff i ∈ S := by
  induction n with
  | zero => intro i; rw [pow_zero, coeff_one]; split_ifs; exacts [one_mem S, zero_mem S]
  | succ n e => exact pow_succ f n ▸ coeff_mul_mem_subsemiring e h
end ProPGrothendieck.CurveTowers.T.R
