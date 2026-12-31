import Mathlib
import AnabelianGeometry.Foundations.FunctionFields.ArtinSchreierCurve.GenusLowerBound
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace H

open Polynomial PadicSections.B

variable {q : ℕ} {k : Type} [Field k] [IsDomain (ArtinSchreierRing q k)]

theorem baseCoord_mem_of_ne_placeAtInfinity (hq : 2 ≤ q) (hodd : Odd q) (V : HPlace k (ArtinSchreierFunctionField q k))
    (hV : V ≠ ArtinSchreierPlaceAtInfinity hq) : ArtinSchreierBaseCoord q k ∈ V.1 := by
  by_contra h
  exact hV (place_unique_of_artinSchreierBaseCoord_notMem hq hodd V _ h (artinSchreierPlaceAtInfinity_spec hq))

theorem artinSchreier_monomial_mem_riemannRochSpace (hq : 2 ≤ q) (hodd : Odd q) (n i j : ℕ) (h : q * i + 2 * j ≤ n) :
    InL (Finsupp.single (ArtinSchreierPlaceAtInfinity (k := k) hq) (n : ℤ)) (ArtinSchreierBaseCoord q k ^ i * ArtinSchreierRoot q k ^ j) := by
  intro V t ht
  by_cases hV : V = ArtinSchreierPlaceAtInfinity hq
  · subst hV
    have hP := artinSchreierPlaceAtInfinity_spec (k := k) hq
    obtain ⟨-, -, hγ⟩ := artinSchreierPoleValue_spec hq hodd _ hP
    rw [Finsupp.single_eq_same, valuation_uniformizer_eq_poleValue_inv hq hodd _ hP t ht, artinSchreier_valuation_monomial hq hodd _ hP,
      inv_zpow', neg_neg, zpow_natCast]
    exact pow_le_pow_right₀ hγ.le h
  · have hta := baseCoord_mem_of_ne_placeAtInfinity hq hodd V hV
    have h0 : (Finsupp.single (ArtinSchreierPlaceAtInfinity (k := k) hq) (n : ℤ)) V = 0 := by
      simp [hV]
    rw [h0, neg_zero, zpow_zero]
    exact (V.1.valuation_le_one_iff _).2 (mul_mem (pow_mem hta _) (pow_mem (artinSchreierRoot_mem_of_baseCoord_mem hq V hta) _))

theorem linearIndependent_artinSchreier_monomials (hq : 2 ≤ q) :
    LinearIndependent k (fun x : ℕ × Fin q => ArtinSchreierBaseCoord q k ^ x.1 * ArtinSchreierRoot q k ^ (x.2 : ℕ)) := by
  convert linearIndependent_artinSchreierMonomialBasis q k hq using 1
  funext x
  obtain ⟨i, j⟩ := x
  exact (algebraMap_artinSchreierMonomialBasis q k hq i j).symm

theorem lower_l (hq : 2 ≤ q) (hodd : Odd q) (n : ℕ)
    [FiniteDimensional k (LSp (Finsupp.single (ArtinSchreierPlaceAtInfinity (k := k) hq) (n : ℤ)))] :
    ((Finset.range (n + 1) ×ˢ (Finset.univ : Finset (Fin q))).filter
      (fun x => q * x.1 + 2 * (x.2 : ℕ) ≤ n)).card ≤
      Module.finrank k (LSp (Finsupp.single (ArtinSchreierPlaceAtInfinity (k := k) hq) (n : ℤ))) := by
  set S := (Finset.range (n + 1) ×ˢ (Finset.univ : Finset (Fin q))).filter
      (fun x => q * x.1 + 2 * (x.2 : ℕ) ≤ n) with hS
  have hli := (linearIndependent_artinSchreier_monomials (k := k) hq).comp (fun x : S => x.1) Subtype.val_injective
  have h1 := finrank_span_eq_card hli
  have hle : Submodule.span k (Set.range ((fun x : ℕ × Fin q => ArtinSchreierBaseCoord q k ^ x.1 *
      ArtinSchreierRoot q k ^ (x.2 : ℕ)) ∘ (fun x : S => x.1))) ≤
      LSp (Finsupp.single (ArtinSchreierPlaceAtInfinity (k := k) hq) (n : ℤ)) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    apply Submodule.subset_span
    exact artinSchreier_monomial_mem_riemannRochSpace hq hodd n x.1.1 x.1.2 (Finset.mem_filter.1 x.2).2
  have := Submodule.finrank_mono hle
  rw [h1, Fintype.card_coe] at this
  exact this

end H
end PadicSections
