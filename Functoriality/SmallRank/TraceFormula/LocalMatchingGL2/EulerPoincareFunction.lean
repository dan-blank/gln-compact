import Functoriality.SmallRank.TraceFormula.LocalMatchingGL2.Statements
section
open scoped Classical
open Matrix
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer
noncomputable section
namespace HilbertGaloisRepresentation
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
theorem inv_val (g : GLv (Fin 2) v) : (g⁻¹).val = (g.val.det)⁻¹ • !![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0] := by
  rw [Matrix.coe_units_inv, Matrix.inv_def, adjugate_fin_two, Ring.inverse_eq_inv']
def mk2 (a b c d : Fv F v) (h : a * d - b * c ≠ 0) : GLv (Fin 2) v :=
  GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d] (by rwa [det_fin_two_of])
@[simp] theorem mkFinTwo_val (a b c d : Fv F v) (h) : (mk2 a b c d h).val = !![a, b; c, d] := rfl
theorem ext2 {g h : GLv (Fin 2) v} (a : g.val 0 0 = h.val 0 0) (b : g.val 0 1 = h.val 0 1)
    (c : g.val 1 0 = h.val 1 0) (d : g.val 1 1 = h.val 1 1) : g = h := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> assumption
theorem val_mul_fin_two_apply (g h : GLv (Fin 2) v) (i j : Fin 2) : (g * h).val i j = g.val i 0 * h.val 0 j + g.val i 1 * h.val 1 j := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
theorem mem_K2 {g : GLv (Fin 2) v} : g ∈ IntegralGLSubgroup v (Fin 2) ↔
    (‖g.val 0 0‖ ≤ 1 ∧ ‖g.val 0 1‖ ≤ 1 ∧ ‖g.val 1 0‖ ≤ 1 ∧ ‖g.val 1 1‖ ≤ 1) ∧ ‖g.val.det‖ = 1 := by
  rw [mem_integralGL_iff_norm_det, IsIntegralMatrix₃]
  simp [Fin.forall_fin_two, and_assoc]
theorem ent {g : GLv (Fin 2) v} (h : g ∈ IntegralGLSubgroup v (Fin 2)) (i j : Fin 2) : ‖g.val i j‖ ≤ 1 := by
  obtain ⟨⟨a, b, c, d⟩, -⟩ := mem_K2.1 h
  fin_cases i <;> fin_cases j <;> assumption
theorem mem_iwahoriGL2 {g : GLv (Fin 2) v} : g ∈ IwahoriGL2 v ↔ g ∈ IntegralGLSubgroup v (Fin 2) ∧ ‖g.val 1 0‖ < 1 := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  induction h using Subgroup.closure_induction with
  | mem x h => exact h
  | one => exact ⟨one_mem _, by simp⟩
  | mul x y _ _ hx hy =>
    refine ⟨mul_mem hx.1 hy.1, ?_⟩
    rw [val_mul_fin_two_apply]
    refine norm_add_lt_of_lt_local ?_ ?_
    · rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (ent hy.1 0 0)) hx.2
    · rw [norm_mul, mul_comm]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (ent hx.1 1 1)) hy.2
  | inv x _ hx =>
    refine ⟨inv_mem hx.1, ?_⟩
    have e : (x⁻¹).val 1 0 = (x.val.det)⁻¹ * -x.val 1 0 := by rw [inv_val]; simp
    rw [e, norm_mul, norm_inv, (mem_K2.1 hx.1).2, norm_neg, inv_one, one_mul]
    exact hx.2
theorem isOpen_Iw₂ : IsOpen (IwahoriGL2 v : Set (GLv (Fin 2) v)) := by
  have : (IwahoriGL2 v : Set (GLv (Fin 2) v)) = (IntegralGLSubgroup v (Fin 2) : Set _) ∩ {g | ‖g.val 1 0‖ < 1} := by
    ext g
    exact mem_iwahoriGL2
  rw [this]
  refine integralGLSubgroup_open.inter (isOpen_lt ?_ continuous_const)
  exact continuous_norm.comp (Units.continuous_val.matrix_elem 1 0)
def ResidueRepresentatives₂ (v : Pl F) : Finset (Fv F v) := (exists_reps v).choose
theorem residueRepresentatives_spec : ((ResidueRepresentatives₂ v).card : ℝ) = qv v ∧ (∀ r ∈ ResidueRepresentatives₂ v, ‖r‖ ≤ 1) ∧
    (∀ r ∈ ResidueRepresentatives₂ v, ∀ r' ∈ ResidueRepresentatives₂ v, ‖r - r'‖ < 1 → r = r') ∧ ∀ x, ‖x‖ ≤ 1 → ∃ r ∈ ResidueRepresentatives₂ v, ‖x - r‖ < 1 :=
  (exists_reps v).choose_spec
def kr (r : Fv F v) : GLv (Fin 2) v := mk2 1 0 r 1 (by simp)
def w0 (v : Pl F) : GLv (Fin 2) v := mk2 0 1 1 0 (by simp)
theorem paramElement_inv_eq_neg (r : Fv F v) : (kr r)⁻¹ = kr (-r) :=
  inv_eq_of_mul_eq_one_right (ext2 (by simp [val_mul_fin_two_apply, kr]) (by simp [val_mul_fin_two_apply, kr]) (by simp [val_mul_fin_two_apply, kr]) (by simp [val_mul_fin_two_apply, kr]))
theorem w0_inv : (w0 v)⁻¹ = w0 v :=
  inv_eq_of_mul_eq_one_right (ext2 (by simp [val_mul_fin_two_apply, w0]) (by simp [val_mul_fin_two_apply, w0]) (by simp [val_mul_fin_two_apply, w0]) (by simp [val_mul_fin_two_apply, w0]))
theorem kr_mem_integralGL2 {r : Fv F v} (h : ‖r‖ ≤ 1) : kr r ∈ IntegralGLSubgroup v (Fin 2) :=
  mem_K2.2 ⟨by simpa [kr] using h, by simp [kr, det_fin_two_of]⟩
theorem w0_K : w0 v ∈ IntegralGLSubgroup v (Fin 2) := mem_K2.2 ⟨by simp [w0], by simp [w0, det_fin_two_of]⟩
theorem weyl_mul_lowerUnipotent_entry_one_zero (r : Fv F v) : (w0 v * kr r).val 1 0 = 1 := by simp [val_mul_fin_two_apply, w0, kr]
theorem lowerUnipotent_mul_weyl_entry_one_zero (r : Fv F v) : (kr r * w0 v).val 1 0 = 1 := by simp [val_mul_fin_two_apply, w0, kr]
theorem lowerUnipotent_mul_entry_one_zero (r s : Fv F v) : (kr r * kr s).val 1 0 = r + s := by simp [val_mul_fin_two_apply, kr]
theorem weyl_mul_entry_one_zero (k : GLv (Fin 2) v) : (w0 v * k).val 1 0 = k.val 0 0 := by simp [val_mul_fin_two_apply, w0]
def rp : Option (ResidueRepresentatives₂ v) → IntegralGLSubgroup v (Fin 2)
  | none => ⟨w0 v, w0_K⟩
  | some r => ⟨kr r.1, kr_mem_integralGL2 (residueRepresentatives_spec.2.1 _ r.2)⟩
abbrev IwahoriCosetSpace₂ (v : Pl F) : Type := IntegralGLSubgroup v (Fin 2) ⧸ (IwahoriGL2 v).subgroupOf (IntegralGLSubgroup v (Fin 2))
theorem iwahoriCoset_eq_iff {a b : IntegralGLSubgroup v (Fin 2)} : (a : IwahoriCosetSpace₂ v) = b ↔ a.1⁻¹ * b.1 ∈ IwahoriGL2 v := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  rfl
theorem bijective_rp : Function.Bijective fun o : Option (ResidueRepresentatives₂ v) => (rp o : IwahoriCosetSpace₂ v) := by
  refine ⟨fun o o' e => ?_, fun κ => ?_⟩
  · have e' := (mem_iwahoriGL2.1 (iwahoriCoset_eq_iff.1 e)).2
    rcases o with _ | ⟨r, hr⟩ <;> rcases o' with _ | ⟨r', hr'⟩
    · rfl
    · simp only [rp, w0_inv, weyl_mul_lowerUnipotent_entry_one_zero, norm_one, lt_irrefl] at e'
    · simp only [rp, paramElement_inv_eq_neg, lowerUnipotent_mul_weyl_entry_one_zero, norm_one, lt_irrefl] at e'
    · simp only [rp, paramElement_inv_eq_neg, lowerUnipotent_mul_entry_one_zero, neg_add_eq_sub] at e'
      have := residueRepresentatives_spec.2.2.1 _ hr' _ hr e'
      simp [this]
  · obtain ⟨⟨k, hk⟩, rfl⟩ := QuotientGroup.mk_surjective κ
    by_cases c : ‖k.val 0 0‖ < 1
    · refine ⟨none, iwahoriCoset_eq_iff.2 (mem_iwahoriGL2.2 ⟨mul_mem (inv_mem w0_K) hk, ?_⟩)⟩
      simp only [rp, w0_inv, weyl_mul_entry_one_zero]
      exact c
    · have c1 : ‖k.val 0 0‖ = 1 := le_antisymm (ent hk 0 0) (not_lt.1 c)
      have ne : k.val 0 0 ≠ 0 := fun e => by simp [e] at c1
      obtain ⟨r, hr, lt⟩ := residueRepresentatives_spec.2.2.2 (k.val 1 0 / k.val 0 0) (by rw [norm_div, c1, div_one]; exact ent hk 1 0)
      refine ⟨some ⟨r, hr⟩, iwahoriCoset_eq_iff.2 (mem_iwahoriGL2.2 ⟨mul_mem (inv_mem (kr_mem_integralGL2 (residueRepresentatives_spec.2.1 _ hr))) hk, ?_⟩)⟩
      have e : ((kr r)⁻¹ * k).val 1 0 = (k.val 1 0 / k.val 0 0 - r) * k.val 0 0 := by
        rw [paramElement_inv_eq_neg, val_mul_fin_two_apply]
        simp [kr]
        field_simp
        ring
      change ‖((kr r)⁻¹ * k).val 1 0‖ < 1
      rw [e, norm_mul, c1, mul_one]
      exact lt
end HilbertGaloisRepresentation
end
end
