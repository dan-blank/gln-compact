module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.NormalFields
public import AbcConjecture.NumberFields.HeightInequalities.Effective.PolynomialBounds.PolynomialSizes

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Normal.NormalFields.Directions
open MvPolynomial NumberField AbcVojtaHyperbolicity AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four
open AbcNumberFields.V.Sharp (absAt)
open Fintype (card)

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}

omit [Fintype σ] [DecidableEq σ] in
theorem exists_slope_eq_sum {S : Type} [Field S] (𝒮 : Sheet γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    ∃ D : γ ⊕ Fin s → S, ∀ z, 𝒮.slope c t ϑ z f = ∑ k, z k * D k := by
  refine ⟨fun k => evalRoot c t ϑ (f.sum fun n b => Polynomial.monomial n (pderiv k b)) -
    evalRoot c t ϑ (Polynomial.derivative f) * evalRoot c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b)) /
      evalRoot c t ϑ (Polynomial.derivative 𝒮.W), fun z => ?_⟩
  simp only [Sheet.slope, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype σ] [DecidableEq σ] in
theorem exists_logSlope_eq_sum {S : Type} [Field S] (𝒮 : Sheet γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (l : σ ⊕ Fin r) : ∃ L : γ ⊕ Fin s → S, ∀ z, 𝒮.logSlope c t ϑ z l = ∑ k, z k * L k := by
  obtain ⟨D, hD⟩ := exists_slope_eq_sum 𝒮 c t ϑ (𝒮.A l)
  obtain ⟨D', hD'⟩ := exists_slope_eq_sum 𝒮 c t ϑ 𝒮.B
  refine ⟨fun k => D k / evalRoot c t ϑ (𝒮.A l) - D' k / evalRoot c t ϑ 𝒮.B, fun z => ?_⟩
  simp only [Sheet.logSlope, hD, hD', Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype σ] [DecidableEq σ] in
theorem sum_elim_mul {S : Type} [CommRing S] (L : γ ⊕ Fin s → S) (u : γ → S) (y : Fin s → S) :
    ∑ k, Sum.elim u y k * L k = ∑ k, u k * L (.inl k) + ∑ j, y j * L (.inr j) := by
  rw [Fintype.sum_sum_type]; rfl

end AbcNumberFields.Extra.Towers.Normal.NormalFields.Directions
