import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Defs

namespace AbsoluteGrothendieck.SecondMomentDistributions.SubgroupCharts
open AbsoluteGrothendieck.SecondMomentDistributions
open Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem zero_lt_invPrimePow (n : ℕ) : 0 < InvPrimePow₂ p n :=
  zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _

theorem padicInt_norm_add_le_of_le {a b : ℤ_[p]} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  (PadicInt.nonarchimedean a b).trans (max_le ha hb)

theorem padicInt_norm_sub_le_of_le {a b : ℤ_[p]} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a - b‖ ≤ r := by
  rw [sub_eq_add_neg]; exact padicInt_norm_add_le_of_le ha (by rwa [norm_neg])

theorem padicInt_norm_sub_le_iff_of_norm_sub_le {y a z : ℤ_[p]} {r : ℝ} (h : ‖a - z‖ ≤ r) : ‖y - a‖ ≤ r ↔ ‖y - z‖ ≤ r := by
  constructor
  · intro hy
    have e : y - z = (y - a) + (a - z) := by ring
    rw [e]; exact padicInt_norm_add_le_of_le hy h
  · intro hy
    have e : y - a = (y - z) - (a - z) := by ring
    rw [e]; exact padicInt_norm_sub_le_of_le hy h

section Lattice
variable {ι : Type} [Fintype ι]

theorem gc_cell_eq (n : ℕ) (a : Lat p ι) :
    cell p n a = Set.univ.pi fun i => Metric.closedBall (a i) (InvPrimePow₂ p n) := by
  ext x
  simp [cell, Set.mem_pi, Metric.mem_closedBall, dist_eq_norm]

theorem gc_cell_open (n : ℕ) (a : Lat p ι) : IsOpen (cell p n a) := by
  rw [gc_cell_eq]
  exact isOpen_set_pi Set.finite_univ fun i _ =>
    IsUltrametricDist.isOpen_closedBall _ (zero_lt_invPrimePow n).ne'

theorem gc_cell_lc (n : ℕ) (a : Lat p ι) :
    IsLocallyConstant fun x : Lat p ι => if x ∈ cell p n a then (1 : ℂ_[p]) else 0 := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨cell p n x, gc_cell_open n x, fun i => by simpa using (zero_lt_invPrimePow (p := p) n).le, ?_⟩
  intro x' hx'
  have key : x' ∈ cell p n a ↔ x ∈ cell p n a := by
    simp only [cell]
    refine forall_congr' fun i => ?_
    rw [norm_sub_rev (x' i), norm_sub_rev (x i)]
    exact padicInt_norm_sub_le_iff_of_norm_sub_le (hx' i)
  by_cases hx : x ∈ cell p n a
  · rw [if_pos hx, if_pos (key.2 hx)]
  · rw [if_neg hx, if_neg fun h => hx (key.1 h)]

def cellIndicator (n : ℕ) (a : Lat p ι) : LocallyConstant (Lat p ι) ℂ_[p] :=
  ⟨fun x => if x ∈ cell p n a then 1 else 0, gc_cell_lc n a⟩

theorem cellIndicator_apply (n : ℕ) (a x : Lat p ι) :
    cellIndicator n a x = if x ∈ cell p n a then 1 else 0 := rfl

theorem cellIndicator_ind (n : ℕ) (a : Lat p ι) : IsInd p (cellIndicator n a) (cell p n a) := by
  intro x
  rw [cellIndicator_apply]
  exact ⟨fun h => if_pos h, fun h => if_neg h⟩

variable [DecidableEq ι]

def gc_reps (n : ℕ) : Finset (ι → ℕ) := Fintype.piFinset fun _ => Finset.range (p ^ n)

def gc_emb (a : ι → ℕ) : Lat p ι := fun i => ((a i : ℕ) : ℤ_[p])

def gc_rep (n : ℕ) (x : Lat p ι) : ι → ℕ := fun i => (x i).appr n

theorem gc_rep_mem (n : ℕ) (x : Lat p ι) : gc_rep n x ∈ gc_reps (p := p) n := by
  simp only [gc_reps, Fintype.mem_piFinset, Finset.mem_range]
  intro i; exact PadicInt.appr_lt _ _

theorem gc_rep_cell (n : ℕ) (x : Lat p ι) : x ∈ cell p n (gc_emb (gc_rep n x)) := by
  intro i
  have := PadicInt.appr_spec n (x i)
  rw [← PadicInt.norm_le_pow_iff_mem_span_pow] at this
  exact this

theorem gc_rep_unique (n : ℕ) (x : Lat p ι) (b : ι → ℕ) (hb : b ∈ gc_reps (p := p) n)
    (hx : x ∈ cell p n (gc_emb b)) : b = gc_rep n x := by
  funext i
  simp only [gc_reps, Fintype.mem_piFinset, Finset.mem_range] at hb
  have h1 : ‖x i - ((b i : ℕ) : ℤ_[p])‖ ≤ InvPrimePow₂ p n := hx i
  have h2 : ‖x i - (((x i).appr n : ℕ) : ℤ_[p])‖ ≤ InvPrimePow₂ p n := gc_rep_cell n x i
  have h3 : ‖(((b i : ℤ) - ((x i).appr n : ℤ) : ℤ) : ℤ_[p])‖ ≤ InvPrimePow₂ p n := by
    have e : ((((b i : ℤ) - ((x i).appr n : ℤ) : ℤ)) : ℤ_[p]) =
        (x i - (((x i).appr n : ℕ) : ℤ_[p])) - (x i - ((b i : ℕ) : ℤ_[p])) := by
      push_cast; ring
    rw [e]; exact padicInt_norm_sub_le_of_le h2 h1
  rw [PadicInt.norm_int_le_pow_iff_dvd] at h3
  have h4 : (x i).appr n ≡ b i [MOD p ^ n] := by
    rw [Nat.modEq_iff_dvd]; push_cast; exact h3
  exact (h4.eq_of_lt_of_lt (PadicInt.appr_lt _ _) (hb i)).symm

theorem gc_sum_apply {α X : Type} [TopologicalSpace X] (s : Finset α) (c : α → ℂ_[p])
    (e : α → LocallyConstant X ℂ_[p]) (x : X) :
    (∑ a ∈ s, c a • e a) x = ∑ a ∈ s, c a * e a x := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, LocallyConstant.add_apply, ih]
    simp

theorem gc_decomp (n : ℕ) (f : LocallyConstant (Lat p ι) ℂ_[p])
    (hf : ∀ x y : Lat p ι, (∀ i, ‖x i - y i‖ ≤ InvPrimePow₂ p n) → f x = f y) (x : Lat p ι) :
    f x = ∑ a ∈ gc_reps (p := p) n, f (gc_emb a) * cellIndicator n (gc_emb a) x := by
  rw [Finset.sum_eq_single (gc_rep n x)]
  · rw [cellIndicator_apply, if_pos (gc_rep_cell n x), mul_one]
    exact hf _ _ (gc_rep_cell n x)
  · intro b hb hne
    rw [cellIndicator_apply, if_neg, mul_zero]
    intro hx; exact hne (gc_rep_unique n x b hb hx)
  · intro h; exact absurd (gc_rep_mem n x) h

end Lattice

end
end AbsoluteGrothendieck.SecondMomentDistributions.SubgroupCharts
