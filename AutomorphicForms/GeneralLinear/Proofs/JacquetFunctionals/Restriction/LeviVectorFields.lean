import AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Restriction.PolynomialBound
import AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.OneParameterSubgroups
import AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.UnipotentCoordinates.RowDecomposition
import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.UnipotentIntegralBound.InnerIntegral
import AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.IwasawaBounds

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetRestrictionProperties
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

variable {m : ℕ}

def em (x : Fin m → Fin m → 𝕜) : Fin (m + 1) → Fin (m + 1) → 𝕜 := fun a b =>
  Fin.lastCases (motive := fun _ => 𝕜) (Fin.lastCases (motive := fun _ => 𝕜) 1 (fun _ => 0) b) (fun a' => Fin.lastCases (motive := fun _ => 𝕜) 0 (fun b' => x a' b') b) a

theorem em_up (h : GL (Fin m) 𝕜) : (up (Nat.le_succ m) h).val = of (em h.val) := by
  ext a b
  induction a using Fin.lastCases with
  | last => induction b using Fin.lastCases with
    | last => simp [em, LastRowIntegrationFormula.upper_left_embedding_last_last]
    | cast b => simp [em, LastRowIntegrationFormula.up_lc]
  | cast a => induction b using Fin.lastCases with
    | last => simp [em, LastRowIntegrationFormula.up_cl]
    | cast b => simp [em, LastRowIntegrationFormula.up_cc]

theorem contDiff_blockEmbedding₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (em : (Fin m → Fin m → 𝕜) → _) := by
  refine contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
  induction a using Fin.lastCases with
  | last => simp only [em, Fin.lastCases_last]; exact contDiff_const
  | cast a => induction b using Fin.lastCases with
    | last => simp only [em, Fin.lastCases_last, Fin.lastCases_castSucc]; exact contDiff_const
    | cast b => simp only [em, Fin.lastCases_castSucc]; exact contDiff_apply_apply ℝ 𝕜 a b

theorem em_det (x : Fin m → Fin m → 𝕜) (hx : (of x).det ≠ 0) : (of (em x)).det ≠ 0 := by
  have hu : IsUnit (of x) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hx)
  have := em_up hu.unit
  rw [IsUnit.unit_spec] at this
  have e : of (em x) = of (em (of x)) := rfl
  rw [e, ← this]
  exact CellBlockCoordinates.det_val_ne_zero₂ _

theorem smooth_comp_mul_upperBlock {G : GL (Fin (m + 1)) 𝕜 → ℂ} (hG : Sm G) (g₀ : GL (Fin (m + 1)) 𝕜) : Sm fun h : GL (Fin m) 𝕜 => G (g₀ * up (Nat.le_succ m) h) := by
  intro g
  obtain ⟨Φ, h1, h2⟩ := hG (g₀ * up (Nat.le_succ m) g)
  refine ⟨fun x => Φ (em x), h1.comp contDiff_blockEmbedding₂.contDiffOn (fun x hx => em_det x hx), fun h => ?_⟩
  simp only [MonoidHom.id_apply] at h2 ⊢
  rw [map_mul, ← mul_assoc, h2, em_up]
  rfl

def lf (p : Fin m × Fin m × Bool) : Fin (m + 1) × Fin (m + 1) × Bool := (p.1.castSucc, p.2.1.castSucc, p.2.2)
end GeneralLinearForms.Proofs₂.JacquetRestrictionProperties
