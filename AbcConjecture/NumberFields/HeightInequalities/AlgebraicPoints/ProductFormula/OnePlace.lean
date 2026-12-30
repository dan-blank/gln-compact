import AbcConjecture.NumberFields.AllDegrees.Vojta.ExplicitBounds.PolynomialModels
import AbcConjecture.NumberFields.HeightInequalities.Effective.ProductFormula.OnePlace

noncomputable section
namespace AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField Module AbcNumberFields.V AbcNumberFields.SharpDiscriminant.Rat UniformInequality
open AbcNumberFields.V.Rational (specialize Killable Family HasForm)
open AbcNumberFields.V.EffectiveHeightInequalities (Bounded)
open AbcNumberFields.V.EffectiveHeightInequalities.Gate.MasterOWithOf (killable_mono bounded_mono)
open Fintype (card)

namespace MasterWithOf

theorem systemPoint_mono (hL : ScaleLossLaws) {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' B B' : ℕ} {ρ J : ℝ} {c : γ → 𝓞 F}
    {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : 𝓞 F} (h : SystemPoint den num k B ρ J c z τ M) (hk : k ≤ k')
    (hB : B' ≤ B) (hJ : 0 ≤ J) : SystemPoint den num k' B' ρ J c z τ M where
  loss := ((hL F).2 B').2.2 B hB |>.trans h.loss
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  den_ne := h.den_ne
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hJ)⟩

end MasterWithOf

end AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds
