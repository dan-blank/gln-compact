import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.NumberFieldSteps
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SlicesOverNumberField
import GaussianModel.FormsAsCovers.Correspondence.WeilSubgroupLabels

open Complex MeasureTheory
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros LanglandsGroupTheory Automorphic
open scoped Classical

noncomputable section
namespace GeneralLinearForms.B
namespace InducedProductMeanZero

theorem nat {W : Flow} {d : ℕ} {f : W → ℂ} (h : IsChar d f) : ∃ r : ℕ, ∫ g : W.ker, f g ∂haar W = r := by
  obtain ⟨ρ, c, -, e⟩ := h
  simp only [← e]
  exact ⟨_, integral_trace_eq_finrank ⟨ρ.comp W.ker.subtype, c.comp continuous_subtype_val⟩⟩

theorem small {W : Flow} {n m : ℕ} {φ : W → ℂ} (h : IsChar n φ) {χ ψ : W → ℂ} (hχ : χ ∈ Irr W) {τ : ℝ} (hψ : IsChar m ψ)
    (e : ∀ z, ψ z = χ z * exp (τ * W.pos z * I)) : n < m → ∫ g : W.ker, (φ * ψ) g ∂haar W = 0 := by
  refine Curve.char_induction (P := fun n φ => n < m → ∫ g : W.ker, (φ * ψ) g ∂haar W = 0) h (by simp) (fun a b h k l => ?_) fun ρ c u s l => ?_
  · simp only [add_mul, Pi.add_apply]
    rw [integral_add (integrable_haar ((a.mul hψ).continuous.comp' continuous_subtype_val)) (integrable_haar ((b.mul hψ).continuous.comp' continuous_subtype_val)),
      h (by omega), k (by omega), add_zero]
  · obtain ⟨ω, hω, σ, f⟩ := Motives.Conductors.exists_twist ρ c u 0 s
    refine .trans ?_ ((Irr.orthonormal hω (Irr.star hχ)).trans (ite_eq_right fun o => l.ne ?_))
    · congr 1; ext g; simp [e, f, W.mem_ker.1 g.2]
    · have a := f 1
      have b := hψ.map_one.symm.trans (e 1)
      simp [W.mem_ker.1 W.ker.one_mem, o] at a b
      rw [← b] at a
      simp at a
      exact_mod_cast a

end InducedProductMeanZero
open InducedProductMeanZero

end GeneralLinearForms.B
