import Mathlib
noncomputable section
open Filter Topology
namespace ArtinSoluble.ClassicalResults.PS
variable (N : ℕ) (K : Type) [NormedField K]

def BorelSubgroup : Subgroup (GL (Fin N) K) where
  carrier := {g | g.val.BlockTriangular id}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' a b := Matrix.BlockTriangular.mul a b
  inv_mem' {g} a := by have := g.invertible; simpa using Matrix.blockTriangular_inv_of_blockTriangular a

def Cpt [IsUltrametricDist K] : Subgroup (GL (Fin N) K) := ((NormedField.valuation (K := K)).integer.matrix (n := Fin N)).toSubmonoid.units

variable {N K} {a b g : GL (Fin N) K}

theorem reduce (P : (Fin N → K) → Fin N → Prop) (hP : ∀ x : Fin N → K, x ≠ 0 → ∃ c, x c ≠ 0 ∧ P (x · / x c) c) (g : GL (Fin N) K) :
    ∃ b ∈ BorelSubgroup N K, ∃ σ : Equiv.Perm (Fin N), ∀ k, P ((b * g).val k) (σ k) ∧ (b * g).val k (σ k) = 1 ∧ ∀ l < k, (b * g).val l (σ k) = 0 := by
  have key (s : Finset (Fin N)) : ∃ b ∈ BorelSubgroup N K, ∀ k ∈ s, ∃ c, P ((b * g).val k) c ∧ (b * g).val k c = 1 ∧ ∀ l < k, (b * g).val l c = 0 := by
    induction s using Finset.induction_on_min with
    | empty => exact ⟨1, one_mem _, by simp⟩
    | insert m s lt ih =>
    obtain ⟨b, hb, H⟩ := ih
    generalize e : b * g = h at H
    obtain ⟨c, c0, hc⟩ := hP (h.val m) fun z => h.det_ne_zero (Matrix.det_eq_zero_of_row_eq_zero m (congrFun z))
    let y l := if l = m then (h.val m c)⁻¹ - 1 else if l < m then -h.val l c / h.val m c else 0
    let A : Matrix (Fin N) (Fin N) K := .of fun l k => (if l = k then 1 else 0) + if k = m then y l else 0
    have tri : A.BlockTriangular id := fun l k (n : k < l) => by simp only [A, y, Matrix.of_apply]; grind
    obtain ⟨a, ha⟩ : IsUnit A := by
      rw [A.isUnit_iff_isUnit_det, Matrix.det_of_upperTriangular tri]
      exact (Finset.prod_ne_zero_iff.2 fun k _ => by by_cases n : k = m <;> simp [A, y, n, c0]).isUnit
    have val l k : (a * h).val l k = h.val l k + y l * h.val m k := by simp [ha, A, Matrix.mul_apply, add_mul, Finset.sum_add_distrib]
    refine ⟨a * b, mul_mem (show a.val.BlockTriangular id from ha ▸ tri) hb, ?_⟩
    rw [mul_assoc, e, Finset.forall_mem_insert]
    refine ⟨⟨c, ?_⟩, fun k hk => ?_⟩
    · rw [show (a * h).val m = (h.val m · / h.val m c) by funext k; rw [val]; simp [y]; ring]
      exact ⟨hc, div_self c0, fun l n => by rw [val]; simp [y, n, n.ne, c0]⟩
    · obtain ⟨d, h1, h2, h3⟩ := H k hk
      rw [show (a * h).val k = h.val k by funext l; rw [val]; simp [y, (lt k hk).ne', (lt k hk).not_gt]]
      exact ⟨d, h1, h2, fun l n => by rw [val]; simp [h3 l n, h3 m (lt k hk)]⟩
  obtain ⟨b, hb, H⟩ := key .univ
  choose σ hσ using fun k => H k (Finset.mem_univ k)
  exact ⟨b, hb, .ofBijective σ (Function.Injective.of_lt_imp_ne fun l k n e =>
    one_ne_zero ((hσ l).2.1.symm.trans (e ▸ (hσ k).2.2 l n))).bijective_of_finite, hσ⟩

variable [IsUltrametricDist K]

theorem mem_Cpt (det : ‖g.val.det‖ = 1) : g ∈ Cpt N K ↔ ∀ k l, ‖g.val k l‖ ≤ 1 := by
  obtain ⟨O, e, hO⟩ : ∃ O : Subring K, (NormedField.valuation (K := K)).integer = O ∧ ∀ x, ‖x‖ ≤ 1 ↔ x ∈ O := ⟨_, rfl, fun _ => .rfl⟩
  rw [Cpt, e, Submonoid.mem_units_iff]
  simp only [hO]
  refine ⟨fun h => h.1, fun h => ⟨h, fun k l => (hO _).1 ?_⟩⟩
  obtain ⟨A, hA⟩ : ∃ A, O.subtype.mapMatrix A = g.val := ⟨.of fun k l => ⟨g.val k l, h k l⟩, rfl⟩
  rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply, norm_smul, Ring.inverse_eq_inv, norm_inv, det, inv_one, one_mul, ← hA,
    ← RingHom.map_adjugate, hO]
  simp

theorem iwasawa (g : GL (Fin N) K) : ∃ b ∈ BorelSubgroup N K, b * g ∈ Cpt N K := by
  obtain ⟨b, hb, σ, h⟩ := reduce (fun x _ => ∀ l, ‖x l‖ ≤ 1) (fun x n => by
    obtain ⟨d, hd⟩ := Function.ne_iff.1 n
    have : Nonempty _ := ⟨d⟩
    obtain ⟨c, hc⟩ := Finite.exists_max (‖x ·‖)
    exact ⟨c, norm_pos_iff.1 ((norm_pos_iff.2 hd).trans_le (hc d)), fun l => (norm_div _ _).trans_le (div_le_one_of_le₀ (hc l) (norm_nonneg _))⟩) g
  refine ⟨b, hb, (mem_Cpt ?_).2 fun k => (h k).1⟩
  generalize b * g = x at h
  have := (Matrix.det_of_lowerTriangular (x.val.submatrix id σ) fun l k n => (h k).2.2 l n).trans (Finset.prod_eq_one fun k _ => (h k).2.1)
  rw [Matrix.det_permute'] at this
  rcases Int.units_eq_one_or σ.sign with e | e <;> simpa [e] using congrArg norm this

end ArtinSoluble.ClassicalResults.PS
