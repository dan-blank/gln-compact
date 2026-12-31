import Results.Clauses.GaloisRepresentations.IsobaricSums.Defs
import Reciprocity.FontaineMazur.EllipticCurves.TateModule
import Reciprocity.FontaineMazur.EllipticCurves.SatoTate.Statement
import ForMathlib.Modular.Galois.TorsionRepresentation

set_option autoImplicit false

noncomputable section

open Matrix Map UpperHalfPlane ModularForm Modular WeierstrassCurve Real
open scoped Classical

namespace MainClauses.ArithmeticGeometry.Elliptic

open FontaineMazurTheory.Elliptic

theorem level_sep {N : ℕ} [NeZero N] {τ : ℍ} {M M' : MatMod N} (hτ : E₄ τ * E₆ τ ≠ 0) (h0 : ∀ a, M *ᵥ a = 0 ↔ M' *ᵥ a = 0)
    (h : ∀ a, fricke N (M *ᵥ a) τ = fricke N (M' *ᵥ a) τ) : M = M' ∨ M = -M' := by
  refine eq_or_eq_neg_of_separates h0 (r := fun a b => fricke N a τ = fricke N b τ) (fun a ha b hb hab => ?_) h
  refine (torsionValue_eq_iff (τ := τ) ha hb).1 ?_
  simp only [fricke] at hab
  exact mul_left_cancel₀ hτ ((div_left_inj' (discriminant_ne_zero τ)).1 hab)

theorem level_sep_all {N : ℕ} [NeZero N] {τ : ℍ} {M M' : MatMod N} (hτ : E₄ τ * E₆ τ ≠ 0)
    (h : ∀ f ∈ arithmeticModularFunctions N, f M τ = f M' τ) : M = M' ∨ M = -M' := by
  refine level_sep hτ (fun a => ?_) fun a => ?_
  · have := h _ (arithmeticModularFunctions.indicator_mem (fun Y => Y *ᵥ a = 0) fun g Y hg => mul_mulVec_eq_zero_iff a g Y hg)
    by_cases h1 : M *ᵥ a = 0 <;> by_cases h2 : M' *ᵥ a = 0
    · exact iff_of_true h1 h2
    · simp only [if_pos h1, if_neg h2, one_ne_zero] at this
    · simp only [if_neg h1, if_pos h2, zero_ne_one] at this
    · exact iff_of_false h1 h2
  · have := h _ (arithmeticModularFunctions.fricke_mem a)
    simp only [Pi.smul_apply, smul_eq_mul] at this
    have hN : ((6 * N : ℂ) ^ 2) ≠ 0 := pow_ne_zero _ (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 (NeZero.ne N)))
    exact mul_left_cancel₀ hN this

theorem level_disc {τ : ℍ} {A : MatInt} (hA : IsIsogeny A τ τ) (hn : ∀ n : ℤ, A 1 0 * (τ : ℂ) + A 1 1 ≠ n) :
    A.trace ^ 2 ≠ 4 * A.det := by
  intro h
  have h1 := coe_moebiusAct hA.1 τ
  rw [hA.2, eq_div_iff (denom_ne_zero_of_det_pos hA.1 τ)] at h1
  rw [trace_fin_two, det_fin_two] at h
  have h2 : ((A 0 0 : ℂ) + A 1 1) ^ 2 = 4 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by exact_mod_cast h
  have h3 : (2 * (A 1 0 : ℂ) * τ + A 1 1 - A 0 0) ^ 2 = 0 := by linear_combination 4 * (A 1 0 : ℂ) * h1 + h2
  have h4 := congrArg Complex.im (pow_eq_zero_iff two_ne_zero |>.1 h3)
  have h5 : A 1 0 = 0 := by simpa [τ.im_pos.ne'] using h4
  exact hn (A 1 1) (by simp [h5])

theorem level_fricke {N : ℕ} {τ : ℍ} (V : WeierstrassCurve ℂ) {d : ℂ} (hd : d ≠ 0) (h₄ : d ^ 4 * V.c₄ = E₄ τ) (h₆ : d ^ 6 * V.c₆ = E₆ τ)
    (a : Fin 2 → ZMod N) : fricke N a τ = V.c₄ * V.c₆ / V.Δ * (torsionValue N a τ / d ^ 2 - V.b₂ / 12 + V.b₂ / 12) := by
  have hΔ : discriminant τ = d ^ 12 * V.Δ := by
    rw [discriminant_eq_E₄_cube_sub_E₆_sq, ← h₄, ← h₆]
    linear_combination -d ^ 12 / 1728 * V.c_relation
  have h0 : V.Δ ≠ 0 := fun h => discriminant_ne_zero τ (by rw [hΔ, h, mul_zero])
  simp only [fricke]
  rw [hΔ, ← h₄, ← h₆, sub_add_cancel]
  field_simp

end MainClauses.ArithmeticGeometry.Elliptic
