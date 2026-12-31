import Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Functoriality.SmallRank.LFunctions.EpsilonFactors.BrauerInduction
import Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalNonvanishing
open NumberField Matrix Polynomial
open scoped Pointwise Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Gl
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicRepresentationsGL.GaloisRepresentationBasics
variable {x : Pt}
def twI (t : ℝ) (a : BoundedIrreducibleWeilCharacter x.k x.P) : BoundedIrreducibleWeilCharacter x.k x.P := ⟨a.1 * nrm x.k x.P (t * Complex.I), isIrr_tw weil a (by simp)⟩
def twP (z : ℂ) (φ : Par x) : Par x := φ.map fun a => ((twI z.im a.1.1, a.1.2), a.2 + z.re)
lemma Z_tw (z : ℂ) (φ : Par x) (t g) : Z x (twP z φ) t g = Z x φ t g * nrm x.k x.P z g := by
  rw [Z_apply, Z_apply, ← Multiset.sum_map_mul_right]
  refine congrArg Multiset.sum ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun a _ => ?_))
  conv_rhs => rw [← z.re_add_im]
  simp only [Function.comp, TwistedIrreducibleInvariant, twI, Complex.ofReal_add, nrm_add weil, Pi.mul_apply]; ring
lemma tensor_normCharacter_eq_twist (φ : Par x) (z : ℂ) : tenP φ (parameterOfCharacter x (nrm x.k x.P z * WeilDeligneTheory.triv x.W)) = twP z φ :=
  Z_ext fun t g hg => by
    rw [z_tenP weil, invariant_parameterOfCharacter weil x (isB_nrm _), Z_tw, Pi.mul_apply, show WeilDeligneTheory.triv x.W g = 1 from trivialIrreducibleWeilCharacter_apply hg, mul_one]
lemma unramified_twist_iff {t} {a : BoundedIrreducibleWeilCharacter x.k x.P} : IsUnramifiedIrreducible (twI t a) ↔ IsUnramifiedIrreducible a :=
  forall₂_congr fun g hg => by simp [twI, nrm_I weil x _ hg]
lemma xf_twI_eq_xf_add (t : ℝ) (a : BoundedIrreducibleWeilCharacter x.k x.P) (w) : E.xf (twI t a) w = E.xf a (w + t * Complex.I) := by
  simp only [E.xf, unramified_twist_iff]
  split_ifs
  · simp only [twI, Pi.mul_apply, P.nrm_Phi]
    rw [mul_assoc, ← Complex.cpow_add _ _ (q_ne weil x)]; congr 3; ring
  · rfl
lemma Linv_eq_ite_one_add_xf (a : IrrF x) (s) : (locOf x).Linv a s = if IsUnramifiedIrreducible a.1 then 1 + E.xf a.1 (s + (a.2 : ℂ) / 2) else 1 := by
  show (if _ then _ else _) = _
  split_ifs with h
  · simp [E.xf, h, sub_eq_add_neg]
  · rfl
lemma L_tw (z) (φ : Par x) (s) : ParameterLFactorInv (twP z φ) s = ParameterLFactorInv φ (s + z) := by
  refine congrArg Multiset.prod ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun a _ => ?_))
  simp only [Function.comp, Linv_eq_ite_one_add_xf, unramified_twist_iff, xf_twI_eq_xf_add]
  congr 3
  conv_rhs => rw [← z.re_add_im]
  push_cast; ring
lemma eps_tw (z) (φ : Par x) (s) : parameterEpsilon (twP z φ) s = parameterEpsilon φ (s + z) := by
  refine congrArg Multiset.prod ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun a _ => ?_))
  have e : s + z + a.2 = s + (a.2 + z.re : ℝ) + z.im * Complex.I := by
    conv_lhs => rw [← z.re_add_im]
    push_cast; ring
  refine (E.indecomposableEpsilon_eq _ _ _).trans (Eq.trans ?_ (E.indecomposableEpsilon_eq _ _ _).symm)
  simp only [xf_twI_eq_xf_add, e]
  congr 1
  · congr 1
    rw [E.seg_tw, E.seg_tw _ (_ + _ * _), nrm_add weil x _ (_ * _)]
    simp only [twI]; ring
  · exact Finset.prod_congr rfl fun i _ => by congr 1; ring
lemma one_lt_q (x : Pt) : (1 : ℝ) < x.q := by exact_mod_cast (weil.phi x).2.2.1
lemma tw_per (φ : Par x) : twP (2 * Real.pi * Complex.I / Real.log x.q) φ = φ :=
  Z_ext fun t g _ => by
    have l : (Real.log x.q : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos (one_lt_q x)).ne'
    have : nrm x.k x.P (2 * Real.pi * Complex.I / Real.log x.q) g = 1 := by
      show (x.q : ℂ) ^ _ = 1
      rw [Complex.cpow_def_of_ne_zero (q_ne weil x), ← Complex.natCast_log,
        ← Complex.exp_int_mul_two_pi_mul_I (deg x.k x.P g)]
      congr 1; field_simp
    rw [Z_tw, this, mul_one]
lemma eps_mono {φ : Par x} (h : AutomorphicComparison.Mono (parameterEpsilon φ)) :
    ∃ p : ℂ × ℤ, p.1 ≠ 0 ∧ ∀ s : ℂ, p.1 * (x.q : ℂ) ^ (-((p.2 : ℂ) * s)) = parameterEpsilon φ s := by
  obtain ⟨c, A, c0, A0, e⟩ := h
  have l : (Real.log x.q : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos (one_lt_q x)).ne'
  have a0 : (A : ℂ) ≠ 0 := by exact_mod_cast A0.ne'
  have := eps_tw (2 * Real.pi * Complex.I / Real.log x.q) φ 0
  rw [tw_per, e, e, zero_add, Complex.cpow_zero, Complex.cpow_def_of_ne_zero a0, ← Complex.ofReal_log A0.le] at this
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 (mul_left_cancel₀ c0 this).symm
  have hk : (Real.log A : ℂ) = k * Real.log x.q := by
    have p : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp at hk
    linear_combination hk
  refine ⟨(c, -k), c0, fun s => ?_⟩
  rw [e, Complex.cpow_def_of_ne_zero a0, Complex.cpow_def_of_ne_zero (q_ne weil x), ← Complex.natCast_log,
    ← Complex.ofReal_log A0.le, hk]
  congr 2; push_cast; ring
def cf (a : IrrF x × ℝ) : ℂ :=
  if IsUnramifiedIrreducible a.1.1 then a.1.1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-((a.2 : ℂ) + (a.1.2 : ℂ) / 2)) else 0
def inverseLPolynomial (φ : Par x) : ℂ[X] := (φ.map fun a => 1 - C (cf a) * X).prod
lemma pol_ev (φ : Par x) (y) : (inverseLPolynomial φ).eval y = (φ.map fun a => 1 - cf a * y).prod := by
  simp [inverseLPolynomial, eval_multiset_prod]
lemma pol_L (φ : Par x) (s) : (inverseLPolynomial φ).eval ((x.q : ℂ) ^ (-s)) = ParameterLFactorInv φ s := by
  rw [pol_ev]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun a _ => ?_)
  show _ = if _ then _ else _
  unfold cf
  split_ifs
  · rw [mul_assoc, ← Complex.cpow_add _ _ (q_ne weil x)]; congr 3; ring
  · simp
end AutomorphicRepresentationsGL.Gl
