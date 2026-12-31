import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.SL
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part10

noncomputable section
namespace ProPGrothendieck.SO.G
open Polynomial IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.T.K Filter
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v) {σ : F →ₐ[Qb p] F} {δ : ℝ} {a b s : F} {L L' : IntermediateField (Qb p) F}
include hv
omit hv
variable (p) in
def cofiniteClassFilter : Filter {c : Qb p // ‖c‖ ≤ 1} := ⨅ d : Qb p, 𝓟 {c | 1 ≤ ‖c.1 - d‖}
instance cofiniteClassFilter_neBot : (cofiniteClassFilter p).NeBot := by
  classical
  have ex (T : Finset (Qb p)) : ∃ c : Qb p, ‖c‖ ≤ 1 ∧ ∀ d ∈ T, 1 ≤ ‖c - d‖ := by
    let S := insert 0 (T.filter (‖·‖ ≤ 1))
    have S1 : ∀ d ∈ S, ‖d‖ ≤ 1 := by simp [S]
    obtain ⟨c, e⟩ := IsAlgClosed.exists_root (∏ d ∈ S, (X - C d) - 1) (by
      rw [degree_sub_eq_left_of_degree_lt] <;> simp [degree_prod, Finset.insert_ne_empty, S, Finset.card_pos])
    replace e : ∏ d ∈ S, ‖c - d‖ = 1 := by rw [← norm_prod, show ∏ d ∈ S, (c - d) = 1 by simpa [eval_prod, sub_eq_zero] using e, norm_one]
    have na : IsNonarchimedean (NormedField.toAbsoluteValue (Qb p)) := IsUltrametricDist.norm_add_le_max
    have c1 : ‖c‖ ≤ 1 := not_lt.1 fun o => (Finset.prod_induction_nonempty _ (1 < ·) (fun _ _ a b => a.trans_le (le_mul_of_one_le_right (zero_lt_one.trans a).le b.le)) ⟨0, Finset.mem_insert_self _ _⟩ fun d m =>
      o.trans_eq (abv_eq_of_abv_sub_lt₂ na (a := c - d) (b := c) (by rw [sub_sub_cancel_left, AbsoluteValue.map_neg]; exact (S1 d m).trans_lt o)).symm).ne' e
    refine ⟨c, c1, fun d m => not_lt.1 fun o => ?_⟩
    have m' : d ∈ S := Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨m, sub_sub_cancel c d ▸ abv_sub_le_of_le_of_le na (a := c) c1 o.le⟩)
    rw [← Finset.mul_prod_erase _ _ m'] at e
    exact (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) o (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun x n => abv_sub_le_of_le_of_le na c1 (S1 x (Finset.mem_of_mem_erase n)))).ne e
  refine ⟨fun o => ?_⟩
  obtain ⟨T, fT, t, h, e⟩ := mem_iInf.1 (o ▸ mem_bot : (∅ : Set _) ∈ cofiniteClassFilter p)
  obtain ⟨c, c1, k⟩ := ex fT.toFinset
  exact (e.ge (Set.mem_iInter.2 fun d => h d (show (⟨c, c1⟩ : {c : Qb p // ‖c‖ ≤ 1}) ∈ _ from k d (fT.mem_toFinset.2 d.2))) :)
end ProPGrothendieck.SO.G
