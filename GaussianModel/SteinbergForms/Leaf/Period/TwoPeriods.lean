import GaussianModel.SteinbergForms.Leaf.Period.Base

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open Roots (log unity fn)
open Matrix Finset
open scoped MatrixGroups NNReal
variable [SteinbergRankThree.Datum] {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[ℓ] K] [InC K] {n : ℕ} [NeZero n]

namespace Roots
variable {y : Roots ℂ_[ℓ]} {f g : Curve}
theorem ne_of_log (o : log y ≠ 0) : y ≠ 0 := fun h => o (by simp [h])
theorem leg_tElement_ne_zero (o : log y ≠ 0) : y.leg elementT ≠ 0 := fun h => by
  obtain ⟨c, e⟩ := (leg_eq_zero (ne_of_log o)).1 h
  obtain rfl : c = 0 := by simpa [o] using congrArg log e.symm
  simp at e
theorem leg_self (y : Roots ℂ_[ℓ]) : y.leg (fn y) = 0 := by
  obtain rfl | h := eq_or_ne y 0; exacts [by simp, (leg_eq_zero h).2 ⟨1, by simp⟩]
omit [NeZero n] in
theorem leg_mulVec {v : Fin n → Curve} (h : ∀ i, y.leg (v i) = 0) (M : Matrix (Fin n) (Fin n) Curve) (i) : y.leg ((M *ᵥ v) i) = 0 :=
  nonpos_iff_eq_zero.1 (y.leg.map_sum_le (s := univ) (f := fun j => M i j * v j) fun j _ => by simp [h])

end Roots

namespace Shtuka
variable (z : Shtuka K n) {a b : Matrix (Fin n) (Fin n) ℚ_[ℓ]} {Q R : Fin n → Curve}

theorem period_spec : ‖z.period‖ = 1 ∧ (∃ j, z.period j = 1) ∧ ∃ α : Fin n → K, ∀ i j, z.log i j = α i * z.period j := by
  obtain ⟨a, ⟨j, b⟩, c⟩ : ‖z.period‖ ≤ 1 ∧ (∃ j, z.period j = 1) ∧ Submodule.span K (Set.range z.log) ≤ K ∙ z.period := by
    apply Classical.epsilon_spec (p := fun π : Fin n → K => ‖π‖ ≤ 1 ∧ (∃ j, π j = 1) ∧ Submodule.span K (Set.range z.log) ≤ K ∙ π)
    obtain ⟨α, π, h⟩ := z.exists_log
    obtain ⟨k, m⟩ := Finite.exists_max (‖π ·‖)
    simp only [Submodule.span_le, Set.range_subset_iff, SetLike.mem_coe, Submodule.mem_span_singleton, funext_iff, Shtuka.log, h]
    by_cases o : π k = 0
    · exact ⟨1, by simp, ⟨0, rfl⟩, fun i => ⟨0, by simp_all⟩⟩
    · exact ⟨(π · / π k), (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by simpa using div_le_one_of_le₀ (m j) (norm_nonneg _),
        ⟨k, div_self o⟩, fun i => ⟨α i * π k, fun j => by simp; field_simp⟩⟩
  choose α e using fun i => Submodule.mem_span_singleton.1 (c (Submodule.subset_span ⟨i, rfl⟩))
  exact ⟨a.antisymm (by simpa [b] using norm_le_pi_norm z.period j), ⟨j, b⟩, α, fun i j => (congrFun (e i) j).symm⟩

omit [NeZero n] in
theorem log_smul (a : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (i) : (a • z).log i = ∑ k, a i k • z.log k := by ext; simp [Shtuka.log, entry_smul, site_apply]
omit [NeZero n] in
theorem period_smul (h : a.det ≠ 0) : (a • z).period = z.period := by
  have (a : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (z : Shtuka K n) : Submodule.span K (Set.range (a • z).log) ≤ .span K (Set.range z.log) :=
    Submodule.span_le.2 <| Set.range_subset_iff.2 fun i => by
      rw [log_smul]; exact Submodule.sum_mem _ fun k _ => Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  rw [period, period, (this a z).antisymm (by simpa [smul_smul, h] using this a⁻¹ (a • z))]

def second (u : Fin n → ℚ_[ℓ]) : ℝ≥0 :=
  (Finset.univ.sup fun i => z.base.leg (∑ j, u j • z.mat.adjugate j i)) / Finset.univ.sup fun j => Finset.univ.sup fun i => z.base.leg (z.mat.adjugate j i)

structure IsDual (Q : Fin n → Curve) : Prop where
  off : log z.base ≠ 0
  kills (i) : z.base.leg (∑ j, z.mat i j * Q j) = 0
  le (j) : z.base.leg (Q j) ≤ 1
  unit : ∃ j, z.base.leg (Q j) = 1

variable {z}

theorem exists_adjugate (o : log z.base ≠ 0) : ∃ j i, z.base.leg (z.mat.adjugate j i) ≠ 0 := by
  by_contra! h
  have y := Roots.ne_of_log o
  choose N e using fun j i => Roots.fn_dvd y (k := n - 1) (by
    have := Curve.frob.toRingHom.map_adjugate z.mat
    rw [frob_mat, adjugate_smul, Fintype.card_fin] at this; exact congrFun₂ this j i) (h j i)
  have d := det_adjugate z.mat
  rw [show z.mat.adjugate = fn z.base • of N from Matrix.ext e, det_smul, det_eq, Fintype.card_fin, ← pow_sub_one_mul (NeZero.ne n), mul_pow,
    mul_assoc, mul_comm, mul_left_inj' (by simp [y])] at d
  simpa [Roots.leg_self, Roots.leg_tElement_ne_zero o] using congrArg z.base.leg d.symm

theorem leg_mat_adjugate (k i) : z.base.leg (∑ j, z.mat k j * z.mat.adjugate j i) = 0 := by
  rw [← mul_apply, mul_adjugate]; simp [det_eq, Roots.leg_self]

theorem leg_cross (o : log z.base ≠ 0) (h : ∀ i, z.base.leg (∑ j, z.mat i j * Q j) = 0) (k : ∀ i, z.base.leg (∑ j, z.mat i j * R j) = 0) (u v : Fin n → Curve) :
    z.base.leg (u ⬝ᵥ Q * v ⬝ᵥ R - v ⬝ᵥ Q * u ⬝ᵥ R) = 0 := by
  obtain ⟨j, i, d⟩ := exists_adjugate o
  obtain ⟨A, _, _, φ, e⟩ : ∃ (A : Type) (_ : Field A) (_ : DecidableEq A) (φ : Curve →+* A), ∀ f, z.base.leg f = 0 ↔ φ f = 0 :=
    ⟨z.base.leg.supp.ResidueField, _, Classical.decEq _, algebraMap .., fun f => by simp⟩
  simp only [Ne, e, adjugate_apply, φ.map_det] at h k d ⊢
  have (Q : Fin n → Curve) (h : ∀ i, φ (∑ j, z.mat i j * Q j) = 0) : φ ∘ Q = φ (Q j) • (φ.mapMatrix (z.mat.updateRow i (Pi.single j 1)))⁻¹ *ᵥ Pi.single i 1 := by
    rw [← mulVec_smul, show φ (Q j) • Pi.single i 1 = φ.mapMatrix (z.mat.updateRow i (Pi.single j 1)) *ᵥ φ ∘ Q from ?_, mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit d), one_mulVec]
    ext l; obtain rfl | e := eq_or_ne l i
    · simp [mulVec, dotProduct, Pi.single_apply]
    · simpa [mulVec, dotProduct, e] using (h l).symm
  simp only [map_sub, map_mul, φ.map_dotProduct, this Q h, this R k, dotProduct_smul, smul_eq_mul]; ring

namespace IsDual
theorem ne (h : z.IsDual Q) : z.base ≠ 0 := Roots.ne_of_log h.off
theorem sup (h : z.IsDual Q) : (univ.sup fun j => z.base.leg (Q j)) = 1 :=
  let ⟨j, e⟩ := h.unit; (Finset.sup_le fun j _ => h.le j).antisymm (le_sup_of_le (mem_univ j) e.ge)

theorem exists_mul (h : z.IsDual Q) (k : ∀ i, z.base.leg (∑ j, z.mat i j * R j) = 0) : ∃ c, ∀ u, z.base.leg (u ⬝ᵥ R) = z.base.leg (u ⬝ᵥ Q) * c := by
  obtain ⟨j, e⟩ := h.unit
  refine ⟨z.base.leg (R j), fun u => ?_⟩
  simpa [e] using (z.base.leg.map_add_supp (Pi.single j 1 ⬝ᵥ Q * u ⬝ᵥ R) (leg_cross h.off h.kills k u (Pi.single j 1))).symm

theorem second (h : z.IsDual Q) (u) : z.second u = z.base.leg (∑ j, u j • Q j) := by
  choose c e using fun i => h.exists_mul (leg_mat_adjugate · i)
  have f (i j) : z.base.leg (z.mat.adjugate j i) = z.base.leg (Q j) * c i := by simpa using e i (Pi.single j 1)
  obtain ⟨j, i, d⟩ := exists_adjugate h.off
  simp only [dotProduct] at e
  simp only [Shtuka.second, Algebra.smul_def, e, f, ← NNReal.mul_finset_sup, ← NNReal.finset_sup_mul, h.sup, one_mul]
  exact mul_div_cancel_right₀ _ fun o => d (by simp [f, (Finset.sup_eq_bot_iff _ _).1 o i])

theorem sl_smul (h : z.IsDual Q) (γ : SL(n, ℚ_[ℓ])) : (γ • z).IsDual Q := by
  have e : (γ • z).base = z.base := by simp [Shtuka.sl_smul, base_smul]
  refine ⟨e ▸ h.off, fun i => ?_, e ▸ h.le, e ▸ h.unit⟩
  change (γ • z).base.leg (((γ.1 • z).mat *ᵥ Q) i) = 0
  rw [e, mat_smul, ← mulVec_mulVec]; exact Roots.leg_mulVec h.kills ..
end IsDual

@[simp] theorem base_sl_smul (γ : SL(n, ℚ_[ℓ])) : (γ • z).base = z.base := by simp [sl_smul, base_smul]
omit [NeZero n] in @[simp] theorem period_sl_smul (γ : SL(n, ℚ_[ℓ])) : (γ • z).period = z.period := z.period_smul (a := γ.1) (by simp)
omit [NeZero n] in @[simp] theorem first_sl_smul (γ : SL(n, ℚ_[ℓ])) : (γ • z).first = z.first := by unfold first; simp
@[simp] theorem isDual_sl_smul (γ : SL(n, ℚ_[ℓ])) : (γ • z).IsDual Q ↔ z.IsDual Q := ⟨fun h => by simpa using h.sl_smul γ⁻¹, (·.sl_smul γ)⟩

def dual (z : Shtuka K n) : Fin n → K := Classical.epsilon fun d => ∃ Q, z.IsDual Q ∧ ∀ j, ‖toC (d j) - z.base.sharp (Q j)‖₊ ≤ z.base.blur
theorem dual_sl_smul (γ : SL(n, ℚ_[ℓ])) : (γ • z).dual = z.dual := by simp [dual]

def Admissible (δ : ℝ≥0) (z : Shtuka K n) : Prop := ∀ A : Submodule ℚ_[ℓ] (Fin n → ℚ_[ℓ]),
  (∃ l, ‖l‖ ≤ 1 ∧ (∀ u ∈ A, u ⬝ᵥ l = 0) ∧ δ ≤ z.first l) ∨ ∃ u ∈ A, ‖u‖ ≤ 1 ∧ δ ≤ z.second u

end Shtuka
end SteinbergForms.Leaf
