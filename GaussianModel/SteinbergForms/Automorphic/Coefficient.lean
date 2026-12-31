import GaussianModel.LanglandsGroup.PrimeLabels.Main
import GaussianModel.LanglandsGroup.Models.Copies
import GaussianModel.LanglandsGroup.Models.Defs

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Integers Filter ComplexConjugate LanglandsGroupTheory
open GaussianFoundations.Ideles (Place pnorm)
open Maass.Legs (Selects)

structure IsCoefficient {G : Type} [Group G] [TopologicalSpace G] (φ : G → ℂ) : Prop where
  continuous : Continuous φ
  finite : ∃ (d : ℕ) (a b : Fin d → G → ℂ), ∀ g h, φ (g * h) = ∑ i, a i g * b i h

def translating {G : Type} [Group G] [TopologicalSpace G] (V : Submodule ℂ (G → ℂ)) : Submodule ℂ C(G, ℂ) where
  carrier := {f | ∀ g, (f <| g * ·) ∈ V}
  zero_mem' _ := V.zero_mem
  add_mem' a b g := V.add_mem (a g) (b g)
  smul_mem' c _ a g := V.smul_mem c (a g)

instance {G : Type} [Group G] [TopologicalSpace G] (V : Submodule ℂ (G → ℂ)) [FiniteDimensional ℂ V] : FiniteDimensional ℂ (translating V) :=
  .of_injective (V₂ := V) ⟨⟨fun f => ⟨_, f.2 1⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩ fun _ _ e => by ext g; simpa using congr(($e).1 g)

namespace IsCoefficient
variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] {φ : G → ℂ} (h : IsCoefficient φ)
include h

theorem comp (q : H →ₜ* G) : IsCoefficient (φ ∘ q) :=
  have ⟨d, a, b, e⟩ := h.finite
  ⟨h.continuous.comp q.continuous, ⟨d, (a · ∘ q), (b · ∘ q), by simp [e]⟩⟩

theorem star : IsCoefficient fun g => conj (φ g) :=
  have ⟨d, a, b, e⟩ := h.finite
  ⟨Complex.continuous_conj.comp h.continuous, ⟨d, fun i g => conj (a i g), fun i g => conj (b i g), by simp [e]⟩⟩

theorem inv [ContinuousInv G] : IsCoefficient fun g => φ g⁻¹ :=
  have ⟨d, a, b, e⟩ := h.finite
  ⟨h.continuous.comp continuous_inv, d, fun i g => b i g⁻¹, fun i g => a i g⁻¹, by simp [e, mul_comm]⟩

theorem twist (χ : G →ₜ* Circle) : IsCoefficient fun g => χ g * φ g :=
  have ⟨d, a, b, e⟩ := h.finite
  ⟨(continuous_subtype_val.comp χ.continuous).mul h.continuous, ⟨d, fun i g => χ g * a i g, fun i g => χ g * b i g, by simp [e, Finset.mul_sum, mul_mul_mul_comm]⟩⟩

theorem exists_basis [ContinuousMul G] : ∃ (d : ℕ) (b : Fin d → C(G, ℂ)) (a : Fin d → G → ℂ) (c : Fin d → Fin d → G → ℂ),
    (∀ g h, φ (g * h) = ∑ i, a i g * b i h) ∧ ∀ i g h, b i (g * h) = ∑ j, c i j g * b j h := by
  obtain ⟨d, a, b, e⟩ := h.finite
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
  have := Module.Free.of_divisionRing ℂ (translating (.span ℂ (.range b)))
  have B := Module.finBasis ℂ (translating (.span ℂ (.range b)))
  have (f : translating (.span ℂ (.range b))) (g) : ∃ a : _ → ℂ, ∀ h, f.1 (g * h) = ∑ i, a i * (B i).1 h :=
    ⟨_, fun h => by simpa only [Submodule.coe_sum, ContinuousMap.sum_apply] using! congr(($(B.sum_repr ⟨f.1.comp (.mulLeft g), fun k => by simpa [mul_assoc] using f.2 (g * k)⟩)).1 h).symm⟩
  choose c k using this
  exact ⟨_, (B ·), _, _, k ⟨⟨φ, h.continuous⟩, fun g => (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨(a · g), by ext; simp [e]⟩⟩, fun i => k (B i)⟩

theorem exists_finset [ContinuousMul G] : ∃ T : Finset G, ∀ u c, (∀ g ∈ T, φ (g * u * g⁻¹) = c) → ∀ g, φ (g * u * g⁻¹) = c := by
  obtain ⟨d, b, a, c, e, k⟩ := h.exists_basis
  let v (g : G) : (Fin d → Fin d → ℂ) × ℂ := (fun i j => a i g * b j g⁻¹, 1)
  obtain ⟨κ, t, -, span, i⟩ := exists_linearIndependent' ℂ v
  have := i.finite
  refine ⟨(Set.finite_range t).toFinset, fun u z m g => ?_⟩
  let l : (Fin d → Fin d → ℂ) × ℂ →ₗ[ℂ] ℂ := ∑ i, ∑ j, c i j u • ⟨⟨(·.1 i j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have val (g) : l (v g) = φ (g * u * g⁻¹) := by rw [mul_assoc, e]; simp [l, v, k, Finset.mul_sum, mul_left_comm]
  refine (val g).symm.trans ((LinearMap.eqOn_span (g := z • .snd ..) ?_ (span.ge (Submodule.subset_span ⟨g, rfl⟩))).trans (mul_one z))
  rintro _ ⟨i, rfl⟩
  exact (val _).trans ((m _ (by simp)).trans (mul_one z).symm)

end IsCoefficient

variable {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {Θ : Integers.Theta L} {a : Place F → ℂ}

variable (Θ a) in
def CoefficientIn : Prop := ∃ (Z : Flow) (N : Cover Θ Z) (Λ : Labels N F) (φ : Λ.group → ℂ), IsCoefficient φ ∧
  ∀ᶠ 𝔭 in cofinite, (pnorm 𝔭).Prime → ∃ u, Λ.IsFrob 𝔭 u ∧ ∀ g, φ (g * u * g⁻¹) = a 𝔭

variable (a) in
def Coefficient : Prop := ∀ (L : Lin) [World L] [Integers.Large L], Equipped L → Reaches L fun _ _ Θ => CoefficientIn Θ a

end SteinbergForms
