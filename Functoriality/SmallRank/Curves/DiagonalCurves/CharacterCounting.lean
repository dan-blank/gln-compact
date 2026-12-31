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
open NumberField IsDedekindDomain Complex
open scoped Classical
noncomputable section
namespace DiagonalCurves
structure Sym (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) (e : ℕ) where
  ζ : 𝓞 K
  prim : IsPrimitiveRoot ζ e
  fld : ∀ w : RamanujanSelberg.Pl K, Field (𝓞 K ⧸ w.asIdeal)
  fin : ∀ w : RamanujanSelberg.Pl K, Fintype (𝓞 K ⧸ w.asIdeal)
  χ : ∀ w : RamanujanSelberg.Pl K, MulChar (𝓞 K ⧸ w.asIdeal) ℂ
  res : ∀ (w : RamanujanSelberg.Pl K) (x ξ : 𝓞 K), (e : 𝓞 K) ∉ w.asIdeal → x ∉ w.asIdeal → ξ ^ e = 1 →
    ξ - x ^ ((Ideal.absNorm w.asIdeal - 1) / e) ∈ w.asIdeal → χ w (Ideal.Quotient.mk _ x) = ι ξ
def Sym.J {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ} {e : ℕ} (D : Sym K ι e) (i j : ℕ) (w : RamanujanSelberg.Pl K) : ℂ :=
  letI := D.fin w; -jacobiSum (D.χ w ^ i) (D.χ w ^ j)
end DiagonalCurves
end
end
section
open Finset Polynomial NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace DiagonalCurves.JacobiSumOrbitFactors
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
def Aut (N : 𝓞 F) (d : ℕ) (α : RamanujanSelberg.Pl F → Multiset ℂ) : Prop := (∃ S : RamanujanSelberg.RealIsobaricSum F, S.rank = d ∧ S.Unitary ∧
  (∀ τ, ∃ Z, S.HasIsobaricInfinitesimalCharacter τ Z ∧ Z + Z = d • {1 / 2, -1 / 2}) ∧ ∀ v, N ∉ v.asIdeal → S.HasIsobaricSatakeParameters v (α v)) ∧
  ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun v : {v : RamanujanSelberg.Pl F // N ∉ v.asIdeal} =>
    ((α v.1).map fun z : ℂ => (1 - √(RamanujanSelberg.q v.1) * z * (RamanujanSelberg.q v.1 : ℂ) ^ (-s))⁻¹).prod) (L s)
theorem multiset_map_finset_sum₂₂ {I : Type} (s : Finset I) (α : I → Multiset ℂ) (g : ℂ → ℂ) : (∑ i ∈ s, α i).map g = ∑ i ∈ s, (α i).map g :=
  map_sum (Multiset.mapAddMonoidHom g) α s
theorem Aut.sum {N : 𝓞 F} {I : Type} [Fintype I] {d : I → ℕ} {α : I → RamanujanSelberg.Pl F → Multiset ℂ}
    (h : ∀ i, Aut N (d i) (α i)) : Aut N (∑ i, d i) fun v => ∑ i, α i v := by
  choose S h1 h2 h3 h4 using fun i => (h i).1
  choose L h5 h6 using fun i => (h i).2
  choose Z h3 h7 using h3
  let u := (Fintype.equivFin (Σ i, Fin (S i).r)).symm
  have hs : ∀ {M : Type} [AddCommMonoid M] (g : (Σ i, Fin (S i).r) → M), ∑ k, g (u k) = ∑ i, ∑ j, g ⟨i, j⟩ :=
    fun g => (u.sum_comp g).trans (Fintype.sum_sigma g)
  refine ⟨⟨⟨_, fun k => (S (u k).1).f (u k).2, fun k => (S (u k).1).x (u k).2⟩, ?_, fun k => h2 _ _, fun τ => ?_,
    fun v hv => ?_⟩, fun s => ∏ i, L i s, by fun_prop, fun s hs => ?_⟩
  · exact (hs fun x => ((S x.1).f x.2).n).trans (sum_congr rfl fun i _ => h1 i)
  · choose b hb hZ using fun i => h3 i τ
    refine ⟨∑ i, Z i τ, ⟨fun k => b _ (u k).2, fun k => hb _ _, ?_⟩, by simp [← sum_add_distrib, h7, sum_smul]⟩
    exact (sum_congr rfl fun i _ => hZ i).trans (hs fun x => (b x.1 x.2).map fun z : ℂ => z + (S x.1).x x.2).symm
  · choose b hb hZ using fun i => h4 i v hv
    exact ⟨fun k => b _ (u k).2, fun k => hb _ _, (sum_congr rfl fun i _ => hZ i).trans
      (hs fun x => (b x.1 x.2).map fun z : ℂ => z * (RamanujanSelberg.q v ^ (-(S x.1).x x.2) : ℝ)).symm⟩
  · simpa only [multiset_map_finset_sum₂₂, Multiset.prod_sum] using hasProd_prod (s := univ) fun i _ => h6 i s hs
end DiagonalCurves.JacobiSumOrbitFactors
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
