import Mathlib
import AnabelianGeometry.Foundations.Curves.ExactForms.SpanningFamily
import AnabelianGeometry.Foundations.Curves.ExactForms.DistinctOrdersModP
import AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.ValuesLinear

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem frobeniusBasisCoeff_pow_const_add_sum {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) {ι : Type} [Fintype ι] (τ : C.F) (hτ : Δ.dr τ ≠ 0) (l : ι → C.F) (c₀ : Ω) (c : ι → Ω)
    (j : Fin p) (hj : (j : ℕ) ≠ 0) :
    FrobeniusBasisCoeff p τ (algebraMap Ω C.F c₀ + ∑ m, c m • l m) j ^ p =
      ∑ m, algebraMap Ω C.F (c m) * FrobeniusBasisCoeff p τ (l m) j ^ p := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hU.1
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  have : IsAlgClosed Ω := hU.2.2.1
  have hDe2 := PadicSections.G.Mv.derivationStatementTwo_holds p K k Ω hp hU C hC Δ
  have hspec : ∀ f : C.F, τ ^ p * f = ∑ i, FrobeniusBasisCoeff p τ f i ^ p * τ ^ (i : ℕ) := by
    intro f
    have hex : ∃ a : Fin p → C.F, τ ^ p * f = ∑ i, a i ^ p * τ ^ (i : ℕ) :=
      (hDe2.2.1 τ hτ (τ ^ p * f)).exists
    unfold FrobeniusBasisCoeff; rw [dif_pos hex]; exact Classical.choose_spec hex
  choose d hd using fun m => IsAlgClosed.exists_pow_nat_eq (c m) hp.pos
  obtain ⟨d₀, hd₀⟩ := IsAlgClosed.exists_pow_nat_eq c₀ hp.pos
  set h := algebraMap Ω C.F c₀ + ∑ m, c m • l m
  set a : Fin p → C.F := fun i => (if (i : ℕ) = 0 then algebraMap Ω C.F d₀ * τ else 0) +
    ∑ m, algebraMap Ω C.F (d m) * FrobeniusBasisCoeff p τ (l m) i with ha
  have hap : ∀ i : Fin p, a i ^ p = (if (i : ℕ) = 0 then algebraMap Ω C.F c₀ * τ ^ p else 0) +
      ∑ m, algebraMap Ω C.F (c m) * FrobeniusBasisCoeff p τ (l m) i ^ p := by
    intro i
    simp only [a]
    rw [add_pow_char, sum_pow_char]
    congr 1
    · split_ifs
      · rw [mul_pow, ← map_pow, hd₀]
      · exact zero_pow hp.ne_zero
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_pow, ← map_pow, hd m]
  have hdec : τ ^ p * h = ∑ i, a i ^ p * τ ^ (i : ℕ) := by
    simp_rw [hap, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    have h0 : ∑ i : Fin p, (if (i : ℕ) = 0 then algebraMap Ω C.F c₀ * τ ^ p else 0) * τ ^ (i : ℕ) =
        algebraMap Ω C.F c₀ * τ ^ p := by
      rw [Finset.sum_eq_single (⟨0, hp.pos⟩ : Fin p)]
      · simp
      · intro b _ hb
        rw [if_neg (fun h => hb (Fin.ext h)), zero_mul]
      · simp
    rw [h0, Finset.sum_comm]
    have h1 : ∀ m, ∑ i : Fin p, algebraMap Ω C.F (c m) * FrobeniusBasisCoeff p τ (l m) i ^ p * τ ^ (i : ℕ) =
        algebraMap Ω C.F (c m) * (τ ^ p * l m) := by
      intro m
      rw [hspec (l m), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [h1]
    simp only [h, mul_add, Finset.mul_sum, Algebra.smul_def]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun m _ => by ring
  have huniq := (hDe2.2.1 τ hτ (τ ^ p * h)).unique (hspec h) hdec
  rw [huniq, hap, if_neg hj, zero_add]

end PadicSections.G
