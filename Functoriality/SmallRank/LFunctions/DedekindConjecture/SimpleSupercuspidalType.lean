import Functoriality.SmallRank.PadicGroups.Iwahori.OrderFiltration
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.PadicGroups.Iwahori.Decomposition
import Mathlib
import Functoriality.SmallRank.Statements.CuspForms.Defs
section
open NumberField Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture
abbrev RealGeneralLinearGroup (n : ℕ) := GL (Fin n) ℝ
section defs
variable {n : ℕ}
def cyc {A : Type} [CommRing A] (g : Matrix (Fin n) (Fin n) A) (ξ : Fin n → A) : Matrix (Fin n) (Fin n) A :=
  of fun i => ξ ᵥ* g ^ i.val
def Sep (P : ℝ[X]) : Prop := P.Separable ∧ ∀ z ∈ P.aroots ℂ, ∀ z' ∈ P.aroots ℂ, ‖z‖ = ‖z'‖ → z' = z ∨ z' = conj z
end defs
end DedekindConjecture
end
end
section
open Matrix MeasureTheory Topology Filter Set
open scoped ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture
namespace archb
section mat
variable {n : ℕ}
abbrev MM (n : ℕ) := Fin n → Fin n → ℝ
def vl (g : RealGeneralLinearGroup n) : MM n := fun i j => g.val i j
theorem val_emb : IsEmbedding (Units.val : RealGeneralLinearGroup n → Matrix (Fin n) (Fin n) ℝ) :=
  Units.isEmbedding_val_mk' (f := Inv.inv) (fun A hA => (continuousAt_matrix_inv A (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((isUnit_iff_isUnit_det A).1 hA).ne_zero)).continuousWithinAt) fun u => by simp
theorem isEmbedding_realGL_entries : IsEmbedding (vl : RealGeneralLinearGroup n → MM n) := val_emb
theorem det_cont : Continuous fun m : MM n => (of m).det :=
  (continuous_id.matrix_det : Continuous fun m : Matrix (Fin n) (Fin n) ℝ => m.det)
theorem det_open : IsOpen {m : MM n | (of m).det ≠ 0} := isOpen_ne_fun det_cont continuous_const
theorem range_vl_eq_det_ne_zero : Set.range (vl : RealGeneralLinearGroup n → MM n) = {m | (of m).det ≠ 0} := by
  ext m
  constructor
  · rintro ⟨g, rfl⟩
    exact ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  · intro h
    exact ⟨((isUnit_iff_isUnit_det (of m)).2 (isUnit_iff_ne_zero.2 h)).unit, rfl⟩
theorem isOpenEmbedding_vl : IsOpenEmbedding (vl : RealGeneralLinearGroup n → MM n) := ⟨isEmbedding_realGL_entries, by rw [range_vl_eq_det_ne_zero]; exact det_open⟩
instance : LocallyCompactSpace (RealGeneralLinearGroup n) := isOpenEmbedding_vl.locallyCompactSpace
instance : SecondCountableTopology (RealGeneralLinearGroup n) := isEmbedding_realGL_entries.isInducing.secondCountableTopology
end mat
end archb
end DedekindConjecture
end
end
section
open scoped Classical ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture.WhittakerBoundedFamilies
variable {n : ℕ} {ι V : Type} [AddCommGroup V] [Module ℂ V]
def Bd (ev : V →ₗ[ℂ] ι → (Fin n → ℝ) → ℂ) (F : (Fin n → ℝ) → ℝ) : Prop := ∀ v, ∃ C, 0 ≤ C ∧ ∀ a x, ‖ev v a x‖ ≤ C * F x
variable {E : Fin n → Fin n → Module.End ℂ V} {ev : V →ₗ[ℂ] ι → (Fin n → ℝ) → ℂ} {σ : ℝ}
theorem Bd.mono {F G} (h : Bd ev F) (hG : ∀ x, F x ≤ G x) : Bd ev G := fun v =>
  let ⟨C, c0, hC⟩ := h v; ⟨C, c0, fun a x => (hC a x).trans (mul_le_mul_of_nonneg_left (hG x) c0)⟩
end DedekindConjecture.WhittakerBoundedFamilies
end
end
