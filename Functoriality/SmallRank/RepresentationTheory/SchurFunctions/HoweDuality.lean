import Functoriality.SmallRank.RepresentationTheory.SchurFunctions.SymplecticDenominatorFormula
open Matrix Finset Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer
abbrev Dom (n : ℕ) := {μ : Fin n → ℤ // Antitone μ ∧ 0 ≤ lastZ μ}
theorem Dom.nonneg {n : ℕ} (μ : Dom n) (i) : 0 ≤ μ.1 i := μ.2.2.trans (lastEntry_le_of_antitone μ.2.1 i)
def lamN {n : ℕ} (μ : Dom n) (i : Fin n) : ℕ := (μ.1 i + (n - 1 - i)).toNat
theorem shiftedWeight_cast {n : ℕ} (μ : Dom n) (i : Fin n) : (lamN μ i : ℤ) = μ.1 i + (n - 1 - i) :=
  Int.toNat_of_nonneg (by have := μ.nonneg i; have := i.2; omega)
theorem strictAnti_shiftedWeight {n : ℕ} (μ : Dom n) : StrictAnti (lamN μ) := fun i j h => by
  have := shiftedWeight_cast μ i; have := shiftedWeight_cast μ j; have := μ.2.1 h.le; have : (i : ℕ) < j := h
  omega
def eD {n : ℕ} (p : Dom n × Equiv.Perm (Fin n)) : Fin n → ℕ := fun k => lamN p.1 (p.2 k)
theorem eD_injective {n : ℕ} : Function.Injective (eD (n := n)) := by
  rintro ⟨μ, σ⟩ ⟨ν, τ⟩ h
  have e : lamN μ = lamN ν := ((strictAnti_shiftedWeight μ).range_inj (strictAnti_shiftedWeight ν)).1 (by
    rw [← σ.surjective.range_comp (lamN μ), ← τ.surjective.range_comp (lamN ν)]; exact congrArg Set.range h)
  refine Prod.ext (Subtype.ext (funext fun i => ?_)) (Equiv.ext fun k => (strictAnti_shiftedWeight μ).injective ?_)
  · have := shiftedWeight_cast μ i; have := shiftedWeight_cast ν i; have := congrFun e i; simp only; omega
  · exact (congrFun h k).trans (congrFun e _).symm
theorem mem_range_eD_of_injective {n : ℕ} {l : Fin n → ℕ} (h : Function.Injective l) : l ∈ Set.range (eD (n := n)) := by
  let σ := Tuple.sort fun k => -(l k : ℤ)
  have sm : StrictMono ((fun k => -(l k : ℤ)) ∘ σ) := (Tuple.monotone_sort _).strictMono_of_injective
    fun a b e => σ.injective (h (by simpa using e))
  let μ : Fin n → ℤ := fun i => l (σ i) - (n - 1 - i)
  have hμ : Antitone μ ∧ 0 ≤ lastZ μ := by
    cases n with
    | zero => exact ⟨fun i => i.elim0, by simp [lastZ, dotProduct]⟩
    | succ m =>
      refine ⟨Fin.antitone_iff_succ_le.2 fun i => ?_, ?_⟩
      · have := sm (Fin.castSucc_lt_succ (i := i))
        simp only [Function.comp, μ, Fin.val_succ, Fin.val_castSucc] at this ⊢
        push_cast; omega
      · rw [lastZ, dotProduct]
        refine sum_nonneg fun i _ => ?_
        rw [eA]; split_ifs with e
        · simp only [μ]; omega
        · simp
  refine ⟨(⟨μ, hμ⟩, σ⁻¹), funext fun k => ?_⟩
  simp [eD, lamN, μ]
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem hs_congr {α : Type} {f g : α → ℂ} {a b : ℂ} (h : HasSum f a) (e : ∀ x, g x = f x) (e' : b = a) :
    HasSum g b := by rw [e', funext e]; exact h
theorem det_rows {A : Matrix (Fin n) (Fin n) ℂ} {B : Fin n → ℝ} (h : ∀ i j, ‖A i j‖ ≤ B i) :
    ‖A.det‖ ≤ n.factorial * ∏ i, B i := by
  rw [det_apply']
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (∏ i, B i) fun σ _ => ?_).trans
    (by simp [Fintype.card_perm]))
  have : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
  rw [norm_mul, this, one_mul, norm_prod, ← Equiv.prod_comp σ B]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _
end WhittakerFunctionals
