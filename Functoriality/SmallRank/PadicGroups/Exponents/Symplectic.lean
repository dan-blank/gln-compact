import Functoriality.SmallRank.PadicGroups.Exponents.RootSums
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.G2
open AdelicSymplecticBasics G1 G4
open Polynomial
theorem smooth_of {H Y : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [AddCommGroup Y]
    [Module ℂ Y] {E : Representation ℂ H Y} (h : ∀ ξ, ∀ᶠ g in 𝓝 1, E g ξ = ξ) : Smooth E := fun ξ =>
  Subgroup.isOpen_of_mem_nhds
    { carrier := {g | E g ξ = ξ}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        change E (a * b) ξ = ξ; rw [map_mul, Module.End.mul_apply, hb, ha]
      inv_mem' := fun {a} ha => by
        change E a⁻¹ ξ = ξ
        conv_lhs => rw [← show E a ξ = ξ from ha, ← Module.End.mul_apply, ← map_mul]
        simp } (h ξ)
theorem scale {Y : Type} [AddCommGroup Y] [Module ℂ Y] {T : Module.End ℂ Y} {W : Submodule ℂ Y} {B : ℝ}
    {a : ℂ} (ha : a ≠ 0) {p : ℂ[X]} (h1 : ∀ x, p.eval x = 0 → ‖x‖ ≤ B) (h2 : ∀ y, aeval T p y ∈ W) :
    ∃ q : ℂ[X], (∀ x, q.eval x = 0 → ‖x‖ ≤ ‖a‖ * B) ∧ ∀ y, aeval (a • T) q y ∈ W := by
  refine ⟨p.comp (C a⁻¹ * X), fun x hx => ?_, fun y => ?_⟩
  · have := h1 (a⁻¹ * x) (by simpa using hx)
    rwa [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 ha)] at this
  · rw [aeval_comp, map_mul, aeval_C, aeval_X, ← Algebra.smul_def, inv_smul_smul₀ ha]; exact h2 y
theorem sum_fundamentalWeight {n i : ℕ} (h : i ≤ n) : ∑ x, om n i x = i := by
  simp [om, Fin.card_filter_val_lt, h]
theorem abs_sum {n : ℕ} {μ μ' : Fin n → ℤ} {π : Equiv.Perm (DoubledIndex₂ n)} (h : ∀ a, wtL μ' a = wtL μ (π a)) :
    ∑ x, |μ' x| = ∑ x, |μ x| := by
  have := Equiv.sum_comp π fun a => |wtL μ a|
  simp only [← h, Fintype.sum_sum_type] at this
  simp only [wtL, Sum.elim_inl, Sum.elim_inr, abs_neg] at this
  omega
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {lam : Fin n → ℤ}
theorem prod_residueCard_rpow {ι : Type} (s : Finset ι) (f : ι → ℝ) : ∏ i ∈ s, qv v ^ f i = qv v ^ ∑ i ∈ s, f i :=
  (Real.rpow_sum_of_pos (residueCard_pos₃ v) f s).symm
variable (v) in
def chi (lam : Fin n → ℤ) (s : ℤ → ℝ) (g : Sp n (Fv F v)) : ℝ :=
  ∏ c ∈ (Finset.univ.image lam).filter (0 < ·), blkAb v lam c g ^ s c
end SymplecticTransfer.G2
