import GaussianModel.MaassForms.TwoLegs.Frobenius.InducedRepresentation
import GaussianModel.MaassForms.TwoLegs.Frobenius.QuadraticEulerFactors
import GaussianModel.Foundations.Motives.Conductors.CrossingMeasures
import GaussianModel.Foundations.Motives.Crossings.InertiaFrobenius

noncomputable section
namespace Maass.Legs.Frobenius
open GaussianFoundations GaussianFoundations.Integers Filter Topology MeasureTheory NumberField ComplexConjugate
open GaussianFoundations.Ideles (U pos Place pnorm primeClass)
open GaussianFoundations.Cross (classes)
open GaussianFoundations.Motives.Conductors (slice slice_univ exists_terms exists_completes completes_product vonMangoldt_pow)

variable {F : Type} [Field F] [NumberField F] {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {ℓ p j M : ℕ}
  {A : Artin F N ℓ} {χ : Cl F →ₜ* Circle} {z w g : Z} {c : Cl F} {H : Subgroup Z} {κ : Measure Z} {t : ℝ} {𝔭 𝔮 : Place F}

theorem conj_mem_classes (m : z ∈ classes H t) (g : Z) : g * z * g⁻¹ ∈ classes H t := by
  obtain ⟨a, u, m, e, rfl⟩ := m
  exact ⟨g * a, u, m, e, by group⟩

theorem exists_conj_pow (a : z ∈ classes H t) (b : w ∈ classes H (j * t)) : ∃ g, ∃ i ∈ classes H 0, w = g * z ^ j * g⁻¹ * i := by
  obtain ⟨a, θ, m, e, rfl⟩ := a; obtain ⟨b, u, k, f, rfl⟩ := b
  exact ⟨b * a⁻¹, _, ⟨b, (θ ^ j)⁻¹ * u, mul_mem (inv_mem (pow_mem m j)) k, by simp [e, f], rfl⟩, by rw [conj_pow]; group⟩

variable (N) in
structure Decomposes (κ : Measure Z) (p : ℕ) (H : Subgroup Z) : Prop where
  fills : ∀ j > (0 : ℕ), ∀ᵐ z ∂slice κ p j, z ∈ classes H (j * Real.log p)
  periods (v : L.Place) : (¬∀ t, ∃ u ∈ N.act.periods v, Z.pos u = t) → ∀ z ∈ N.act.periods v, Z.pos z = Real.log p → z ∈ classes H (Real.log p)

variable (N) in
structure Setting (κ : Measure Z) : Prop where
  zeros : ∃ (𝓔 : Zeros.Energy Z) (S : Zeros.Spectrum Z), 𝓔.Crosses κ ∧ S.Gives 𝓔 ∧ S.Integral
  full : Zeros.Full κ
  small : ∀ V ∈ 𝓝 (1 : Z), ∀ᶠ p : ℕ in atTop, p.Prime → ∃ H, Decomposes N κ p H ∧ ∀ u ∈ H, Z.pos u = 0 → u ∈ V

namespace Setting
variable (s : Setting N κ)
include s

variable (A) in
theorem unramified (n : M ≠ 0) : ∀ᶠ p : ℕ in atTop, p.Prime → ∃ H, Decomposes N κ p H ∧ ∀ i ∈ classes H 0, ∃ c ∈ U F M, (i, c) ∈ A.rel := by
  obtain ⟨V, nhds, small⟩ := exists_small A n
  obtain ⟨r, pos, sub⟩ := Metric.mem_nhds_iff.1 nhds
  refine (s.small _ (Metric.ball_mem_nhds 1 pos)).mono fun p h hp => (h hp).imp fun H => And.imp_right fun near i ⟨g, u, m, z, e⟩ =>
    small _ (Subgroup.forall_mem_zpowers.2 fun k => sub ?_) i (Subgroup.mem_zpowers i)
  rw [← e, conj_zpow, Metric.mem_ball, Crossings.dist_conj]
  exact near _ (zpow_mem m k) (by simp [z])

theorem finite (hp : p.Prime) (pos : 0 < j) : IsFiniteMeasure (slice κ p j) := ⟨by simp [slice_univ s.full hp pos]⟩

variable (two : Module.finrank ℚ F = 2)
include two

variable [Zeros.Riemann] (hp : p.Prime) (ne : 𝔭 ≠ 𝔮) (a : pnorm 𝔭 = p) (b : pnorm 𝔮 = p)
include hp ne a b

end Setting
end Maass.Legs.Frobenius
