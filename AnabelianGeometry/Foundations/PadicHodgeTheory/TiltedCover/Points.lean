import Mathlib
import AnabelianGeometry.Foundations.PadicHodgeTheory.TiltedCover.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section PtA
variable {K : Type} [NormedCommRing K]

theorem cl_one_eq_zero (hN : N1) (Cc : Ce K) : Cc.cl (1 : K) = 0 := by
  have h := ((hN K Cc).2.1 1 1 isUnit_one isUnit_one).1
  rw [mul_one] at h
  exact (left_eq_add.1 h)

theorem cl_prod_eq_sum (hN : N1) (Cc : Ce K) {ι : Type} (s : Finset ι) (g : ι → K) (hg : ∀ i, IsUnit (g i)) :
    Cc.cl (∏ i ∈ s, g i) = ∑ i ∈ s, Cc.cl (g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using cl_one_eq_zero hN Cc
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ← ih]
    exact ((hN K Cc).2.1 _ _ (hg a) (Finset.prod_induction _ IsUnit (fun _ _ h1 h2 => h1.mul h2) isUnit_one (fun i _ => hg i))).1
end PtA

section PtB
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedField S] [NormedCommRing K] {D : PolarGapData r O}

theorem principalUnit_pt (C : PolarGapLaurentChart D S K) (j : Fin (r + 1)) {y : S} (hy : ‖y‖ < 1) : U1 (C.pt j y) := by
  set g : LaurentCoefficientFamily r S := Pi.single j (Pi.single (-1) y) with hg
  have hb : ∀ j' i, ‖g j' i‖ ≤ ‖y‖ := by
    intro j' i
    by_cases hj : j' = j
    · subst hj
      simp only [g, Pi.single_eq_same]
      by_cases hi : i = -1
      · subst hi; simp
      · simp [Pi.single_eq_of_ne hi]
    · simp [g, Pi.single_eq_of_ne hj]
  have hex : ∃ x, C.co x = g := by
    refine (C.rg g).2 ⟨⟨‖y‖, hb⟩, fun j' => ?_⟩
    refine (tendsto_const_nhds (x := (0 : S))).congr' ?_
    filter_upwards [eventually_lt_atBot (-1 : ℤ)] with i hi
    by_cases hj : j' = j
    · subst hj; simp [g, Pi.single_eq_of_ne hi.ne]
    · simp [g, Pi.single_eq_of_ne hj]
  have hco : C.co (C.toLr.of g) = g := Classical.epsilon_spec hex
  show ‖(1 - C.toLr.of g) - 1‖ < 1
  rw [sub_sub_cancel_left, norm_neg]
  exact lt_of_le_of_lt ((C.nr _ ‖y‖ (norm_nonneg _)).2 (fun j' i => by rw [hco]; exact hb j' i)) hy
end PtB

end PadicSections.G.LocalCurveModels
