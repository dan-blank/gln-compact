import AutomorphicForms.GeneralLinear.ArchimedeanParameters.CutoffKernel
import AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.IwasawaDecomposition

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap ContDiff

namespace GeneralLinearForms.Proofs₂.LocalOrderOfZero
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem entryBound_mul₉ {g y : GL (Fin n) 𝕜} {C D : ℝ} (hg : HasEntriesBoundedBy C g) (hy : HasEntriesBoundedBy D y) (hC : 0 ≤ C) (hD : 0 ≤ D) : HasEntriesBoundedBy (((n : ℝ) + 1) * C * D) (g * y) := by
  have key : ∀ (P Q : Matrix (Fin n) (Fin n) 𝕜) (c d : ℝ), 0 ≤ c → 0 ≤ d → (∀ a b, ‖P a b‖ ≤ c) → (∀ a b, ‖Q a b‖ ≤ d) → ∀ a b, ‖(P * Q) a b‖ ≤ ((n : ℝ) + 1) * c * d := by
    intro P Q c d hc hd hP hQ a b
    rw [Matrix.mul_apply]
    calc ‖∑ j, P a j * Q j b‖ ≤ ∑ j : Fin n, ‖P a j * Q j b‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, c * d := Finset.sum_le_sum fun j _ => by rw [norm_mul]; exact mul_le_mul (hP a j) (hQ j b) (norm_nonneg _) hc
      _ = (n : ℝ) * (c * d) := by simp
      _ ≤ ((n : ℝ) + 1) * c * d := by nlinarith [mul_nonneg hc hd]
  intro a b
  refine ⟨?_, ?_⟩
  · rw [Units.val_mul]; exact key _ _ C D hC hD (fun a b => (hg a b).1) (fun a b => (hy a b).1) a b
  · have e : (g * y).inv = y.inv * g.inv := rfl
    rw [e]
    have := key y.inv g.inv D C hD hC (fun a b => (hy a b).2) (fun a b => (hg a b).2) a b
    calc _ ≤ ((n : ℝ) + 1) * D * C := this
      _ = ((n : ℝ) + 1) * C * D := by ring

theorem wt_tr {c : 𝕜} {W : GL (Fin n) 𝕜 → ℂ} (h : IsWhittakerTypeWithGauges c W) (y : GL (Fin n) 𝕜) : IsWhittakerTypeWithGauges c fun g => W (g * y) := by
  obtain ⟨h1, h2, r, B, M, h3⟩ := h
  refine ⟨h1.comp (continuous_mul_const y), fun u g hu => by show W (u * g * y) = _ * W (g * y); rw [mul_assoc]; exact h2 u _ hu, r, fun N => B N * (((n : ℝ) + 1) * bn y) ^ M N, M, ?_⟩
  intro g C hC hg
  have hy : HasEntriesBoundedBy (bn y) y := by
    intro a b
    have t : ‖y.val a b‖ + ‖y.inv a b‖ ≤ ∑ a, ∑ b, (‖y.val a b‖ + ‖y.inv a b‖) := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, (‖y.val a b‖ + ‖y.inv a b‖)) (fun i _ => Finset.sum_nonneg fun j _ => by positivity) (Finset.mem_univ a))
      exact Finset.single_le_sum (f := fun b => ‖y.val a b‖ + ‖y.inv a b‖) (fun j _ => by positivity) (Finset.mem_univ b)
    unfold bn
    constructor <;> nlinarith [norm_nonneg (y.val a b), norm_nonneg (y.inv a b)]
  have hb1 : 1 ≤ bn y := by
    unfold bn
    have : 0 ≤ ∑ a, ∑ b, (‖y.val a b‖ + ‖y.inv a b‖) := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
    linarith
  have hbn := entryBound_mul₉ hg hy (by linarith) (by linarith)
  have h1' : 1 ≤ ((n : ℝ) + 1) * C * bn y := by
    have : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    nlinarith [mul_le_mul this hC (by norm_num) (by linarith)]
  have := h3 (g * y) _ h1' hbn
  have e1 : (fun N => B N * (((n : ℝ) + 1) * C * bn y) ^ M N) = fun N => B N * (((n : ℝ) + 1) * bn y) ^ M N * C ^ M N := by
    funext N; rw [show ((n : ℝ) + 1) * C * bn y = ((n : ℝ) + 1) * bn y * C by ring, mul_pow]; ring
  have e2 : (fun x => W (x * (g * y))) = fun x => W (x * g * y) := by funext x; rw [mul_assoc]
  rw [e1, e2] at this
  exact this

theorem cs {E : Type} [TopologicalSpace E] (Φ : E → ℝ) (h : HasCompactSupport Φ) : HasCompactSupport fun z => (Φ z : ℂ) :=
  h.comp_left Complex.ofReal_zero

end GeneralLinearForms.Proofs₂.LocalOrderOfZero
