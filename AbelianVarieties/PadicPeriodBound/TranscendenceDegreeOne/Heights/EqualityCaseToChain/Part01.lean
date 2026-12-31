import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.EqualityCaseToChain
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.TensorPowerAction

open Filter Matrix Fintype
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations Classical MumfordTateTateForms MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Cx FG
namespace FG
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}
variable [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax} [Fact l.Prime]
omit [Fact l.Prime] in
theorem torsion_tensor_action_congr {j} {σ σ' : (c.X j).G} {v v' : TensorCoordinates₂ g δ (c.Zn j)} (h : (c.X j).χ σ ^ δ • sp δ ((c.X j).r σ⁻¹) v = (c.X j).χ σ' ^ δ • sp δ ((c.X j).r σ'⁻¹) v') (i) :
    trs i σ (tn v) = trs i σ' (tn v') := by
  simp only [trs, Cx.θ, Equiv.apply_symm_apply, tensor_power_action_apply]
  exact congrArg (fun w => (⟨1, ∑ α, single ((Uz δ).at _ α) (false, Fin.ofNat _ i) (tn w α)⟩ : c.AffineMapsAtLevel j)) h

end FG

end TranscendenceDegreeOne.E
