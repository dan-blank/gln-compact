import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke.Sublattices
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Adeles
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.PrimePowers

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField
open scoped Matrix

variable {k : Type} [Field k] [NumberField k] {n r s : ℕ} {v : Place k} {j : ℕ}

open MvPolynomial

namespace HeckeAction

def mono (a : Power k →₀ ℕ) (F : G k n → ℂ) : G k n → ℂ := a.toMultiset.toList.foldr (fun x => heckeX x.1 x.2) F

def actLinearMap₆ (F : G k n → ℂ) : Poly k →ₗ[ℂ] G k n → ℂ := (basisMonomials (Power k) ℂ).constr ℂ (mono · F)

theorem act_eq_actLinearMap (B : Poly k) (F : G k n → ℂ) : act B F = actLinearMap₆ F B := by
  rw [actLinearMap₆, Module.Basis.constr_apply]; rfl

theorem act_monomial (a : Power k →₀ ℕ) (c : ℂ) (F : G k n → ℂ) : act (monomial a c) F = c • mono a F := by
  classical
  by_cases h : c = 0 <;> simp [act, mono, support_monomial, h]

theorem isInt_of_mem_orderSet {a : G k n} (h : a ∈ orderSet n v j) (i i') : IsInt (a i i') := by
  refine isInt_iff_divides.2 fun w => ?_
  by_cases e : w = v
  · exact e ▸ h.2.1 i i'
  · exact ((hasOrder_one w).of_agree (h.1 (some w) (by simpa using e))).1 i i'

theorem absDet_of_mem_orderSet {a : G k n} (h : a ∈ orderSet n v j) : absDet a = ((ResidueFieldSize v : ℝ) ^ j)⁻¹ := by
  have h1 : a.1.det.1 = 1 := by
    have e : infPart a = 1 := by simpa using agree_none_iff.1 (h.1 none (by simp))
    have : a.1.det.1 = (infPart a).1.det := (RingHom.fst ℂ _).map_det a.1
    simp [this, e]
  have h2 : ideleOrd (Matrix.GeneralLinearGroup.det a) = Finsupp.single v (j : ℤ) := by
    ext w
    have := val_eq_ideleOrd (Matrix.GeneralLinearGroup.det a) w
    by_cases e : w = v
    · subst e
      simpa using (WithZero.exp_injective (h.2.2.symm.trans this)).symm
    · have := WithZero.exp_injective (((hasOrder_one w).of_agree (h.1 (some w) (by simpa using e))).2.symm.trans this)
      rw [Finsupp.single_eq_of_ne e]; omega
  have := finNorm_eq_prod (Matrix.GeneralLinearGroup.det a)
  rw [h2, Finsupp.prod_single_index (by simp)] at this
  simpa [absDet, h1] using this

def Comb (S : Set (Option (Place k))) (y M : ℝ) (T : (G k n → ℂ) → G k n → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → G k n) (c : ι → ℂ), (∀ F g, T F g = ∑ i, c i * F (g * (a i)⁻¹)) ∧ ∑ i, ‖c i‖ ≤ M ∧
    ∀ i, a i ∈ SubgroupAtPlaces k n S ∧ (∀ p q, IsInt (a i p q)) ∧ absDet (a i) ∈ Set.Icc (Real.exp (-y)) 1

variable {S S' : Set (Option (Place k))} {y y' M M' : ℝ} {T T' : (G k n → ℂ) → G k n → ℂ}

theorem Comb.mono (h : Comb S y M T) (hS : S ⊆ S') (hy : y ≤ y') (hM : M ≤ M') : Comb S' y' M' T := by
  obtain ⟨ι, _, a, c, e, le, m⟩ := h
  exact ⟨ι, _, a, c, e, le.trans hM, fun i => ⟨At_mono hS (m i).1, (m i).2.1,
    (Real.exp_le_exp.2 (by linarith)).trans (m i).2.2.1, (m i).2.2.2⟩⟩

theorem comb_zero : Comb S y 0 fun _ : G k n → ℂ => 0 :=
  ⟨Empty, inferInstance, nofun, nofun, by simp, by simp, nofun⟩

theorem comb_id : Comb S 0 1 fun F : G k n → ℂ => F :=
  ⟨Unit, inferInstance, 1, 1, by simp, by simp, fun _ => ⟨one_mem _, isInt_of_mem_maximalCompact (one_mem _), by simp⟩⟩

theorem Comb.smul (h : Comb S y M T) (z : ℂ) : Comb S y (‖z‖ * M) fun F => z • T F := by
  obtain ⟨ι, _, a, c, e, le, m⟩ := h
  refine ⟨ι, inferInstance, a, fun i => z * c i, by simp [e, Finset.mul_sum, mul_assoc], ?_, m⟩
  simp only [norm_mul, ← Finset.mul_sum]; gcongr

theorem Comb.add (h : Comb S y M T) (h' : Comb S y M' T') : Comb S y (M + M') fun F => T F + T' F := by
  obtain ⟨ι, _, a, c, e, le, m⟩ := h
  obtain ⟨ι', _, a', c', e', le', m'⟩ := h'
  exact ⟨ι ⊕ ι', inferInstance, Sum.elim a a', Sum.elim c c', by simp [e, e'], by simpa using add_le_add le le',
    Sum.forall.2 ⟨m, m'⟩⟩

theorem Comb.sub (h : Comb S y M T) (h' : Comb S y M' T') : Comb S y (M + M') fun F => T F - T' F := by
  simpa [sub_eq_add_neg] using h.add (h'.smul (-1))

theorem comb_sum {ι : Type*} {s : Finset ι} {T : ι → (G k n → ℂ) → G k n → ℂ} {M : ι → ℝ}
    (h : ∀ i ∈ s, Comb S y (M i) (T i)) : Comb S y (∑ i ∈ s, M i) fun F => ∑ i ∈ s, T i F := by
  induction s using Finset.cons_induction with
  | empty => exact comb_zero
  | cons i s hi ih =>
    simp only [Finset.sum_cons]
    exact (h i (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem Comb.comp (h : Comb S y M T) (h' : Comb S y' M' T') : Comb S (y + y') (M * M') fun F => T (T' F) := by
  obtain ⟨ι, _, a, c, e, le, m⟩ := h
  obtain ⟨ι', _, a', c', e', le', m'⟩ := h'
  refine ⟨ι × ι', inferInstance, fun i => a' i.2 * a i.1, fun i => c i.1 * c' i.2, ?_, ?_, fun i => ⟨?_, fun p q => ?_, ?_⟩⟩
  · simp [e, e', Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
  · simp only [norm_mul, Fintype.sum_prod_type, ← Finset.sum_mul_sum]
    exact mul_le_mul le le' (by positivity) (le_trans (by positivity) le)
  · exact mul_mem (m' _).1 (m _).1
  · rw [Units.val_mul, Matrix.mul_apply]
    exact IsInt.sum fun l _ => ((m' _).2.1 _ _).mul ((m _).2.1 _ _)
  · rw [absDet_mul, add_comm, neg_add, Real.exp_add]
    exact ⟨mul_le_mul (m' _).2.2.1 (m _).2.2.1 (by positivity) (absDet_pos _).le,
      (mul_le_of_le_one_left (absDet_pos _).le (m' _).2.2.2).trans (m _).2.2.2⟩

theorem comb_heckeT (v : Place k) (j : ℕ) :
    Comb {some v} (j * Real.log (ResidueFieldSize v)) (((ResidueFieldSize v : ℝ) ^ (2 * n)) ^ j) (heckeT (n := n) v j) := by
  obtain ⟨R, hR, e⟩ := exists_isReps n v j
  have h1 : (1 : ℝ) ≤ ResidueFieldSize v := by exact_mod_cast (two_le_placeNorm₃ v).trans' one_le_two
  refine ⟨R, inferInstance, (↑), fun _ => (((√(ResidueFieldSize v) : ℝ) : ℂ) ^ (j * (n - 1)))⁻¹, fun F g => ?_, ?_, fun a => ?_⟩
  · rw [e, ← Finset.mul_sum, ← Finset.sum_coe_sort]
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe, pow_right_comm]
    refine (mul_le_of_le_one_right (by positivity) ?_).trans (by exact_mod_cast hR.card_le)
    rw [norm_inv, norm_pow, Complex.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_sqrt.2 h1))
  · have h := hR.mem a a.2
    refine ⟨h.1, isInt_of_mem_orderSet h, ?_⟩
    rw [absDet_of_mem_orderSet h, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by linarith)]
    exact ⟨le_rfl, inv_le_one_of_one_le₀ (one_le_pow₀ h1)⟩

theorem comb_heckeX (v : Place k) (j : ℕ) :
    Comb {some v} (j * Real.log (ResidueFieldSize v)) ((2 ^ j - 1) * ((ResidueFieldSize v : ℝ) ^ (2 * n)) ^ j) (heckeX (n := n) v j) := by
  induction j using Nat.strong_induction_on with | _ j ih => ?_
  have h (i : Fin j) : Comb {some v} (j * Real.log (ResidueFieldSize v)) ((2 ^ i.1 - 1) * ((ResidueFieldSize v : ℝ) ^ (2 * n)) ^ j)
      fun F : G k n → ℂ => heckeX v i (heckeT v (j - i) F) := by
    refine ((ih i i.2).comp (comb_heckeT v (j - i))).mono le_rfl (le_of_eq ?_) (le_of_eq ?_)
    · rw [Nat.cast_sub i.2.le]; ring
    · rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' i.2.le]
  have := ((comb_heckeT (n := n) v j).smul j).sub (comb_sum (s := .univ) fun i _ => h i)
  convert this using 1
  · rw [← Finset.sum_mul, Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (2 ^ ·), geom_sum_eq (by norm_num)]
    norm_num; ring
  · funext F; rw [heckeX]

theorem comb_foldr (l : List (Power k)) (h : ∀ x ∈ l, some x.1 ∈ S) :
    Comb S (l.map deg).sum (Real.exp ((2 * n + 1) * (l.map deg).sum)) fun F : G k n → ℂ => l.foldr (fun x => heckeX x.1 x.2) F := by
  induction l with
  | nil => simpa using comb_id
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Real.exp_add, List.foldr_cons]
    refine Comb.comp (T := heckeX x.1 x.2) ((comb_heckeX x.1 x.2).mono (by simpa using h x (by simp)) (deg_eq x).ge ?_)
      (ih fun x hx => h x (by simp [hx]))
    have h2 : (2 : ℝ) ≤ ResidueFieldSize x.1 := by exact_mod_cast two_le_placeNorm₃ x.1
    rw [show (2 * n + 1 : ℝ) = (2 * n + 1 : ℕ) by simp, Real.exp_nat_mul, exp_deg, size, Nat.cast_pow, pow_succ', pow_right_comm]
    gcongr
    exact (sub_le_self _ zero_le_one).trans (by gcongr)

theorem sum_deg_toList (a : Power k →₀ ℕ) : (a.toMultiset.toList.map deg).sum = monomialDegree a := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single x i => simp [Multiset.nsmul_singleton]

theorem comb_act {B : Poly k} (h : HasDegreeLE y B) :
    Comb {w | ∃ x ∈ B.vars, w = some x.1} y (mass B * Real.exp ((2 * n + 1) * y)) (act (n := n) B) := by
  rw [mass, Finset.sum_mul]
  refine comb_sum fun a ha => Comb.smul ((comb_foldr _ fun x hx => ?_).mono le_rfl ?_ ?_) _
  · exact ⟨x, (mem_vars_iff_mem_support x).2 ⟨a, ha, by simpa using hx⟩, rfl⟩
  · rw [sum_deg_toList]; exact h a ha
  · rw [sum_deg_toList]; gcongr; exact h a ha

end HeckeAction
open HeckeAction

variable (B B' : Poly k) (F F' : G k n → ℂ) (c : ℂ)

@[simp] theorem act_zero : act 0 F = 0 := by simp [act_eq_actLinearMap]
@[simp] theorem act_C : act (C c) F = c • F := by rw [C_apply, act_monomial]; simp [mono]
@[simp] theorem act_one : act 1 F = F := by simpa using act_C F 1
theorem HeckeAction.Comb.isLinearMap {S y M} {T : (G k n → ℂ) → G k n → ℂ} (h : Comb S y M T) : IsLinearMap ℂ T := by
  obtain ⟨ι, _, a, c, e, -⟩ := h
  exact ⟨fun F F' => funext fun g => by simp [e, mul_add, Finset.sum_add_distrib],
    fun z F => funext fun g => by simp [e, Finset.mul_sum, mul_left_comm]⟩

theorem isLinearMap_act : IsLinearMap ℂ (act (n := n) B) :=
  (comb_act (y := ∑ a ∈ B.support, monomialDegree a) fun _ h => Finset.single_le_sum (fun a _ => monomialDegree_nonneg a) h).isLinearMap

theorem act_add_right : act B (F + F') = act B F + act B F' := (isLinearMap_act B).map_add _ _
theorem act_smul_right : act B (c • F) = c • act B F := (isLinearMap_act B).map_smul _ _
@[simp] theorem act_zero_right : act B (0 : G k n → ℂ) = 0 := (isLinearMap_act B).map_zero
end AutomorphicGLn.Family
