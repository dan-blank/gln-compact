import AbelianVarieties.EllipticCurves.TateBadReductionPoints

namespace Map
open WeierstrassCurve Polynomial IsLocalRing
open scoped Classical

section
variable {K L : Type*} [Field K] [Field L] [Algebra K L] (W : WeierstrassCurve K)

lemma exists_basis (p : MvPolynomial (Fin 2) K) : ∃ p₀ p₁ : K[X], ∀ P : Pt W L, P ≠ 0 →
    MvPolynomial.aeval ![xc P, yc P] p = aeval (xc P) p₀ + aeval (xc P) p₁ * yc P := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C a, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨⟨p₀, p₁, hp⟩, q₀, q₁, hq⟩ := And.intro hp hq
    exact ⟨p₀ + q₀, p₁ + q₁, fun P h => by simp only [map_add, hp P h, hq P h]; ring⟩
  | mul_X p i hp =>
    obtain ⟨p₀, p₁, hp⟩ := hp
    fin_cases i
    · exact ⟨p₀ * X, p₁ * X, fun P h => by simp [hp P h]; ring⟩
    · refine ⟨p₁ * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆),
        p₀ - p₁ * (C W.a₁ * X + C W.a₃), fun P h => ?_⟩
      have := equation h
      simp [hp P h] at this ⊢
      linear_combination aeval (xc P) p₁ * this

lemma tendsto_xCoord_cofinite : Filter.Tendsto (xc : Pt W L → L) .cofinite .cofinite := by
  refine .cofinite_of_finite_preimage_singleton fun x => ?_
  by_cases h : ∃ Q : Pt W L, Q ≠ 0 ∧ xc Q = x
  · obtain ⟨Q, h, rfl⟩ := h
    exact (Set.toFinite {0, Q, -Q}).subset fun P hP =>
      (eq_or_ne P 0).imp_right (eq_or_eq_neg · h hP)
  · exact (Set.finite_singleton 0).subset fun P hP => by_contra fun h' => h ⟨P, h', hP⟩

end

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (V : WeierstrassCurve R)

end Map
