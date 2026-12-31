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

end IsCoefficient

variable {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {Θ : Integers.Theta L} {a : Place F → ℂ}

end SteinbergForms
