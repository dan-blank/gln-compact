import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.UnramifiedLimit


open Matrix

namespace PadicSections
namespace B

def ArithShape (Kc : ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Fg : Type) [Group Fg] [TopologicalSpace Fg],
    (Fin g × Bool → Fg) → ∀ (k : Type) [Field k], (AbsGaloisGroup k →* MulAut Fg) → Prop) : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F], IsFunField K F →
    GenusGeTwo K F → {V : HPlace K F | V.deg = 1}.Infinite →
  ∃ (p : ℕ) (_ : Fact p.Prime), 5 ≤ p ∧ ∃ g : ℕ, 4 ≤ g ∧
  ∃ (k : Type) (_ : Field k) (_ : NumberField k) (S : Finset ℕ), p ∈ S ∧
  ∃ (Fg : Type) (_ : Group Fg) (_ : TopologicalSpace Fg) (_ : IsTopologicalGroup Fg)
    (x : Fin g × Bool → Fg), IsPresented p Fg x {surfaceWord g} ∧
  ∃ α : AbsGaloisGroup k →* MulAut Fg, (∀ γ, Continuous (α γ)) ∧
  ∃ (Y : Type) (pt : ℕ → Y), Function.Injective pt ∧
  ∃ c : ℕ → AbsGaloisGroup k → Fg, (∀ i, IsCocycle α (c i)) ∧
    UnrStage k S Fg α c ∧ ContStage k Fg α c ∧ SpecStage k S Fg α c Y pt ∧ KummerTwistedSectionsFinitelyManyPoints k Fg α c ∧
    ∀ (c₀ : AbsGaloisGroup k → Fg) (α' : AbsGaloisGroup k →* MulAut Fg) (φ : ℕ → ℕ),
      IsCocycle α c₀ → IsConjugatedByCocycle α α' c₀ → StrictMono φ →
      (∀ U : Subgroup Fg, U.Normal → IsOpen (U : Set Fg) →
        ∃ i₀, ∀ i, i₀ ≤ i → ∀ γ, rel (c (φ i)) c₀ γ ∈ U) →
      (∀ σ ∈ InertiaElementsOver₂ k {q | q ∉ S}, c₀ σ = 1 ∧ α' σ = 1) →
      Kc p g Fg x k α'

theorem ArithShape.mono
    {Kc₁ Kc₂ : ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Fg : Type) [Group Fg] [TopologicalSpace Fg],
      (Fin g × Bool → Fg) → ∀ (k : Type) [Field k], (AbsGaloisGroup k →* MulAut Fg) → Prop}
    (hm : ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Fg : Type) [Group Fg] [TopologicalSpace Fg]
      (x : Fin g × Bool → Fg) (k : Type) [Field k] (α' : AbsGaloisGroup k →* MulAut Fg),
      Kc₁ p g Fg x k α' → Kc₂ p g Fg x k α') (h : ArithShape Kc₁) : ArithShape Kc₂ := by
  intro K F _ _ _ _ hF hg hinf
  obtain ⟨p, _, hp, g, hg4, k, _, _, S, hS, Fg, _, _, _, x, hx, α, hα, Y, pt, hpt, c, hc, hU,
    hC, hSp, hK, hL⟩ := h K F hF hg hinf
  exact ⟨p, inferInstance, hp, g, hg4, k, inferInstance, inferInstance, S, hS, Fg, inferInstance,
    inferInstance, inferInstance, x, hx, α, hα, Y, pt, hpt, c, hc, hU, hC, hSp, hK,
    fun c₀ α' φ h1 h2 h3 h4 h5 => hm p g Fg x k α' (hL c₀ α' φ h1 h2 h3 h4 h5)⟩

end B
end PadicSections
