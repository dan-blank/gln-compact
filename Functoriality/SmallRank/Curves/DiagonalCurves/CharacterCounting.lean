import Mathlib
import Functoriality.SmallRank.Statements.CuspForms.Statement
section
open Finset
open scoped Classical
noncomputable section
namespace DiagonalCurves.JacobiSumHasseDavenport
variable {k : Type} [Field k] [Fintype k]

instance fintypeChar : Fintype (MulChar k ℂ) := Fintype.ofFinite _

end DiagonalCurves.JacobiSumHasseDavenport
end
end
section
open Polynomial
noncomputable section
namespace DiagonalCurves.JacobiSumHeckeCharacter
abbrev PadicAlgClosureField (p : ℕ) [Fact p.Prime] := PadicAlgCl p
variable {p : ℕ} [Fact p.Prime]

lemma padicComplex_norm_le_one_of_isIntegral {z : PadicAlgClosureField p} (h : IsIntegral ℤ z) : ‖z‖ ≤ 1 := by
  have hv : (Valued.v : Valuation (PadicAlgClosureField p) NNReal).Integers (Valued.v : Valuation (PadicAlgClosureField p) NNReal).valuationSubring :=
    Valuation.valuationSubring.integers _
  have := hv.mem_of_integral h.tower_top
  have h2 : (Valued.v z : NNReal) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 this
  have h3 : ((Valued.v z : NNReal) : ℝ) ≤ 1 := by exact_mod_cast h2
  rwa [PadicAlgCl.valuation_coe] at h3

lemma padicComplex_norm_add_lt₂ {a b : PadicAlgClosureField p} {c : ℝ} (ha : ‖a‖ < c) (hb : ‖b‖ < c) : ‖a + b‖ < c :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)

lemma padicComplex_norm_sub_lt {a b : PadicAlgClosureField p} {c : ℝ} (ha : ‖a‖ < c) (hb : ‖b‖ < c) : ‖a - b‖ < c := by
  rw [sub_eq_add_neg]; exact padicComplex_norm_add_lt₂ ha (by rwa [norm_neg])

lemma padicComplex_norm_sum_lt_one {α : Type*} (s : Finset α) (f : α → PadicAlgClosureField p) (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · obtain ⟨i, hi, h2⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact h2.trans_lt (h i hi)

lemma norm_root {e : ℕ} (he : e ≠ 0) {a : PadicAlgClosureField p} (h : a ^ e = 1) : ‖a‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) he).1 (by rw [← norm_pow, h, norm_one])

end DiagonalCurves.JacobiSumHeckeCharacter
end
end
section
open NumberField IsDedekindDomain
noncomputable section
namespace DiagonalCurves.JacobiSumHeckeCharacter
variable {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ} {e : ℕ} {p : ℕ} [Fact p.Prime]

lemma emb_prod (y : 𝓞 K) : ∏ τ : K →+* ℂ, τ y = ((Algebra.norm ℤ y : ℤ) : ℂ) := by
  have h1 := Algebra.norm_eq_prod_embeddings ℚ ℂ (y : K)
  have h2 : ∏ τ : K →+* ℂ, τ y = ∏ σ : K →ₐ[ℚ] ℂ, σ y :=
    Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) _ _ (fun _ => rfl)
  rw [h2, ← h1, ← Algebra.coe_norm_int]; simp

end DiagonalCurves.JacobiSumHeckeCharacter
end
end
