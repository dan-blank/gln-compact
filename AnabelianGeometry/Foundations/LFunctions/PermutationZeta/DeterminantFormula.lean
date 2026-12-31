import Mathlib
import AnabelianGeometry.Foundations.LFunctions.PermutationZeta.Statements
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

namespace PadicSections
namespace G

open HR
open Classical

theorem zetaEqWeightZeta_holds : ZetaEqWeightZeta := by
  intro k F _ _ _ _ hF s ph hph S H
  have hdeg : ∀ V : B.HPlace k F, V.deg = 1 := PadicSections.V.CPDeg1_main k F hF
  set w : B.HPlace k F → k := fun P => if S P = 0 then grdVal P H else 0 with hw
  ext m
  simp only [grdZeta, weightedOrbitZeta, PowerSeries.coeff_mk]
  change (∑ᶠ E ∈ grdEff s S m, E.prod fun P n => grdVal P H ^ n.toNat) =
    ∑ᶠ E ∈ {E : B.HPlace k F →₀ ℕ | (∀ x, E (ph x) = E x) ∧ (E.sum fun _ a => a) = m},
      E.prod fun x a => w x ^ a
  symm
  rw [finsum_mem_inter_support_eq' _ _
    {E : B.HPlace k F →₀ ℕ | ((∀ x, E (ph x) = E x) ∧ (E.sum fun _ a => a) = m) ∧
      ∀ P, S P ≠ 0 → E P = 0}]
  swap
  · intro E hE
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun h => ⟨h, fun P hP => ?_⟩, fun h => h.1⟩
    by_contra hne
    apply hE
    apply Finset.prod_eq_zero (i := P) (Finsupp.mem_support_iff.2 hne)
    simp [hw, hP, zero_pow hne]
  refine finsum_mem_eq_of_bijOn (fun E => Finsupp.mapRange (fun n : ℕ => (n : ℤ)) (by simp) E)
    ⟨?_, ?_, ?_⟩ ?_
  · rintro E ⟨⟨hfix, hsum⟩, hoff⟩
    refine ⟨fun P => by simp, fun P => by rw [Finsupp.mapRange_apply, Finsupp.mapRange_apply, ← hph, hfix], fun P hP => by simp [hoff P hP], ?_⟩
    unfold B.HDiv.deg
    rw [Finsupp.sum_mapRange_index (fun _ => zero_mul _)]
    rw [← hsum]
    simp only [hdeg, Nat.cast_one, mul_one]
    unfold Finsupp.sum
    push_cast
    rfl
  · intro E1 _ E2 _ h
    ext P
    have := congrArg (fun D => D P) h
    simpa using this
  · rintro E ⟨hnn, hfix, hoff, hd⟩
    refine ⟨Finsupp.mapRange Int.toNat (by simp) E, ⟨⟨fun P => ?_, ?_⟩, fun P hP => ?_⟩, ?_⟩
    · rw [Finsupp.mapRange_apply, Finsupp.mapRange_apply, hph, hfix]
    · apply Nat.cast_injective (R := ℤ)
      rw [Finsupp.sum_mapRange_index (fun _ => rfl), ← hd]
      unfold B.HDiv.deg Finsupp.sum
      push_cast
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [hdeg, Int.toNat_of_nonneg (hnn P)]
      simp
    · simp [hoff P hP]
    · ext P
      simp [Int.toNat_of_nonneg (hnn P)]
  · intro E hE
    rw [Finsupp.prod_mapRange_index (fun _ => by simp)]
    refine Finset.prod_congr rfl fun P hP => ?_
    have hS : S P = 0 := by
      by_contra h
      exact Finsupp.mem_support_iff.1 hP (hE.2 P h)
    simp [hw, hS]

end G
end PadicSections
