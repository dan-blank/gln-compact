import Mathlib
import AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.ValuationBounds
import AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.ValuesOnPowers

noncomputable section

namespace PadicSections
namespace G
namespace PsiLocalImage

open InverseFrobeniusLinearOrders DiscretePlaceValuationBounds PsiValuesOnPowers

theorem dist_aux (p : ℤ) (hp : 0 < p) (d a : ℤ) (ha1 : -p < a) (ha2 : a < p) (h : d * p = a) : a = 0 := by
  rcases lt_trichotomy d 0 with h1 | h1 | h1
  · nlinarith
  · subst h1; omega
  · nlinarith

variable {K : Type} [Field K] (v : ValuationSubring K) {t : K} (ht : OrdOne v t)
  (h0 : v.valuation t ≠ 0)

theorem pw (a : ℤ) (n : ℕ) : (v.valuation t ^ a) ^ n = v.valuation t ^ (a * n) := by
  rw [← zpow_natCast, ← zpow_mul]

include h0 in
theorem term_val {p : ℕ} (hdisc : ∀ x : K, x ≠ 0 → ∃ e : ℤ, v.valuation x = v.valuation t ^ e)
    (b s : K) (σ : ℤ) (hs : v.valuation s = v.valuation t ^ σ) (hb : b ≠ 0) (k : ℕ) :
    ∃ e : ℤ, v.valuation (b ^ p * s ^ k) = v.valuation t ^ (e * p + σ * k) := by
  obtain ⟨e, he⟩ := hdisc b hb
  refine ⟨e, ?_⟩
  rw [map_mul, map_pow, map_pow, he, hs, pw v, pw v, ← zpow_add₀ h0]

include ht h0 in
theorem distinct {p : ℕ} [NeZero p] (hdisc : ∀ x : K, x ≠ 0 → ∃ e : ℤ, v.valuation x = v.valuation t ^ e)
    (b : Fin p → K) (s : K) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (hs : v.valuation s = v.valuation t ^ σ) :
    ∀ i ∈ (Finset.univ : Finset (Fin p)), ∀ i' ∈ (Finset.univ : Finset (Fin p)), i ≠ i' →
      v.valuation (b i ^ p * s ^ (i : ℕ)) ≠ 0 →
      v.valuation (b i ^ p * s ^ (i : ℕ)) ≠ v.valuation (b i' ^ p * s ^ (i' : ℕ)) := by
  intro i _ i' _ hne hz heq
  have hb : ∀ j : Fin p, v.valuation (b j ^ p * s ^ (j : ℕ)) ≠ 0 → b j ≠ 0 := by
    intro j hj hbj; apply hj; rw [hbj, zero_pow (NeZero.ne p), zero_mul, map_zero]
  obtain ⟨e, he⟩ := term_val v h0 hdisc (b i) s σ hs (hb i hz) i
  obtain ⟨e', he'⟩ := term_val v h0 hdisc (b i') s σ hs (hb i' (heq ▸ hz)) i'
  rw [he, he'] at heq
  have hz' := valuation_zpow_injective₂ v ht h0 heq
  have hp : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hi := i.2; have hi' := i'.2
  apply hne; apply Fin.ext
  rcases hσ with rfl | rfl
  · have := dist_aux p hp (e - e') ((i' : ℤ) - i) (by omega) (by omega) (by linarith)
    omega
  · have := dist_aux p hp (e - e') ((i : ℤ) - i') (by omega) (by omega) (by linarith)
    omega


variable {p : ℕ} [Fact p.Prime] [NeZero p] [CharP K p] (Dq : PsiSemilinearData.Dat K p) (hsi : ∀ x, Dq.si x = x ^ p)
  (hdisc : ∀ x : K, x ≠ 0 → ∃ e : ℤ, v.valuation x = v.valuation t ^ e)
include ht h0 hsi hdisc

end PsiLocalImage
end G
end PadicSections
