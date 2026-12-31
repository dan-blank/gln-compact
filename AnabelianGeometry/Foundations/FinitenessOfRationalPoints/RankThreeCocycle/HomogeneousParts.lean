import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.BracketWeights


namespace PadicSections
namespace B
namespace HomogeneousParts

variable {E : Type}

section Lin
variable {p w₁ r : ℕ} [Fact p.Prime] {Λ : WeightedWordData p w₁} (δ : WordDerivationPair Λ r) {v j : ℕ}

theorem D_small (hv : v = w₁ + j) (w' : Fin 3 → ℤ) (b : Fin 2 → ℤ)
    (hw : ∀ k, (p : ℤ) ^ r ∣ w' k)
    (hb : ∀ e e', (p : ℤ) ^ r ∣ b 0 * δ.A 0 e e' + b 1 * δ.A 1 e e') (n : ℕ) (f : WordCombination₃ Λ.E)
    (hf : f ∈ Fil p Λ.wt n) : δ.D v j w' b f ∈ Fil p Λ.wt (n + v + r) := by
  unfold WordDerivationPair.D
  refine add_mem ?_ ?_
  · have h1 := (weightOfMultiple_holds p Λ.wt (n + r) v _).2 (δ.der_cong b hb n f hf)
    rwa [show n + r + v = n + v + r by omega] at h1
  · choose w hw' using hw
    have e : wordBracket₂ Λ.x w' f = (p : ℤ) ^ r • wordBracket₂ Λ.x w f := by
      unfold wordBracket₂
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hw' k, mul_smul]
    rw [e]
    have h1 := (weightOfMultiple_holds p Λ.wt (n + w₁) r _).2 (weightOfBracket_holds p w₁ Λ w n f hf)
    have h2 := (weightOfMultiple_holds p Λ.wt (n + w₁ + r) j _).2 h1
    rwa [show n + w₁ + r + j = n + v + r by omega] at h2

theorem D_lin (u u' u'' : Fin 3 → ℤ) (a a' a'' : Fin 2 → ℤ) (f : WordCombination₃ Λ.E) :
    δ.D v j u a f - (δ.D v j u' a' f + δ.D v j u'' a'' f) =
      δ.D v j (u - u' - u'') (a - a' - a'') f := by
  unfold WordDerivationPair.D wordBracket₂
  simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  module

end Lin

end HomogeneousParts
end B
end PadicSections
