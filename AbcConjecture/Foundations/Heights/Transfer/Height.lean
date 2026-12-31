module

public import AbcConjecture.Foundations.Heights.Transfer.LimitCone
import AbcConjecture.Foundations.Heights.TameOperations.RoundingAndShifts
import AbcConjecture.Foundations.Heights.TameOperations.Scale
import AbcConjecture.Foundations.Heights.DiagonalTruncation.Truncation

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights

open HCone ClipDiagonal
namespace Setup
variable {R : Regime} (S : Setup R)
private theorem heights_nonempty (x : S.X) : {r | ∃ y, S.Rep y x.1 ∧ r = S.ht y}.Nonempty :=
  ⟨_, _, S.rep_rep x, rfl⟩
private theorem heights_nonneg (x : S.X) : ∀ r ∈ {r | ∃ y, S.Rep y x.1 ∧ r = S.ht y}, 0 ≤ r := by
  rintro _ ⟨y, h, rfl⟩
  exact (Adm.tendsto_ht h.1).2

theorem D_le_ht {x : S.X} {y} (h : S.Rep y x.1) : S.D x ≤ S.ht y :=
  csInf_le ⟨0, S.heights_nonneg x⟩ ⟨y, h, rfl⟩
theorem exists_least (x : S.X) : ∃ y, S.Rep y x.1 ∧ S.ht y = S.D x := by
  obtain ⟨y, rep, le⟩ := exists_rep_of_approx (S.rep_rep x) (c := S.D x) fun ε hε => by
    obtain ⟨_, ⟨y, rep, rfl⟩, lt⟩ := exists_lt_of_csInf_lt (S.heights_nonempty x) (lt_add_of_pos_right (S.D x) hε)
    exact ⟨x.1, x.2, y, rep, (dist_self _).trans_lt hε, lt⟩
  exact ⟨y, rep, le.antisymm (S.D_le_ht rep)⟩
theorem exists_standard {a : ℝ≥0} {x : S.X} (hx : x ∈ S.bdd a) :
    ∃ y, S.Rep y x.1 ∧ S.ht y = S.D x ∧ ∀ i, HarderNarasimhan.IsIntegerLabel (y i) ⌈(a : ℝ) * S.lam i⌉₊ := by
  obtain ⟨y, rep, least⟩ := S.exists_least x
  obtain ⟨y', rep', le, lab⟩ := exists_rep_clip rep (n := fun i => ⌈(a : ℝ) * S.lam i⌉₊)
    (TameOperations.ceil_isBigO_range (fun i => by positivity) ((TameOperations.lam_isBigO_range S).const_mul_left a) 0)
    fun ε hε => ⟨a, x.1, hx, (dist_self _).trans_lt hε, .of_forall fun _ => le_rfl⟩
  exact ⟨y', rep', (le.trans_eq least).antisymm (S.D_le_ht rep'), lab⟩
theorem tendsto_clip_atTop (x : S.X) : Tendsto (fun a => S.clip a x) atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨x', hx', close⟩ := Metric.mem_closure_iff.1 x.2.2 (ε / 2) (half_pos hε)
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  filter_upwards [eventually_ge_atTop (a + 1)] with a' ha'
  have short := (lipschitz_ultralimitClip S a').dist_le_mul x.1 x'
  rw [ultralimitClip_eq_of_bounded ha ha', NNReal.coe_one, one_mul] at short
  change dist (S.ultralimitClip a' x.1) x.1 < ε
  linarith [dist_triangle_right (S.ultralimitClip a' x.1) x.1 x']
theorem dense_bdd : Dense (⋃ a, S.bdd a) := fun x =>
  mem_closure_of_tendsto (S.tendsto_clip_atTop x)
    (.of_forall fun a => Set.mem_iUnion.2 ⟨2 * a, S.ultralimitClip_mem_bounded_of_tame a x.1 x.2⟩)
end Setup

end AbcFoundations.Heights
