import GaussianModel.FormsAsCovers.Bounds.FieldMixtures.EigenvalueGenerators

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Bound.Field

open CategoryTheory Limits GaussianFoundations.Laurent Hall Grand Grand.Variety
open GaussianFoundations (Site)
open RamanujanBound (len rank SemiLength)
open QuaternionForms (NRing lies_mul lies_add lies_one lies_zero)

attribute [local instance] Abelian.hasFiniteBiproducts

variable {K 𝔄 B ι κ : Type} [OpField K] [NRing 𝔄] [Ring B] [Fintype ι] [Fintype κ] {C C' : Type*} [Category C] [Abelian C] [Category C'] [Abelian C']
  {X T : C} {X' : C'} {S : Set Site} {D : ℝ}

variable [SemiLength C] [SemiLength C']

variable {ρ : 𝔄 →+* End X} {ρ' : 𝔄 →+* End X'}

theorem IsMixture.sum_nonneg (h : IsMixture ρ) (h' : IsMixture ρ') (W : Words K 𝔄) (D0 : 0 < D) (dom : ∀ x a, part ρ x a 1 ≤ D * part ρ' x a 1)
    (w : κ → 𝔄) (c : κ → ℝ) (s : S.Countable) (ow : ∀ k, Lies S (w k))
    (pos : ∀ x a, Lies Sᶜ x → Lies Sᶜ a → 0 ≤ ∑ k, c k * part ρ' x a (ρ' (w k))) : 0 ≤ ∑ k, c k * size (ρ (w k)) := by
  let P := {x : 𝔄 // Lies Sᶜ x} × {x : 𝔄 // Lies Sᶜ x}
  let o : P := (⟨1, lies_one⟩, ⟨0, lies_zero⟩)
  have le {w} (k : ExactOff ρ S w) (p : P) : |part ρ p.1 p.2 w / D| ≤ part ρ' p.1 p.2 1 := by
    rw [abs_div, abs_of_pos D0, div_le_iff₀' D0]; refine le_trans ?_ (dom ..)
    rw [← k.rank_piece p.1.2 p.2.2, ← h.rank_piece p.1.2 p.2.2, abs_of_nonneg (RamanujanBound.rank_nonneg _)]; exact RamanujanBound.rank_comp_le_right ..
  have sum {f : κ → ℝ} {m} (l : ∀ k, |f k| ≤ m) : -∑ k, c k * f k ≤ (∑ k, |c k|) * m := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun k _ => (neg_le_abs _).trans (by grw [abs_mul, l])
  have top (w) : size w = part ρ o.1 o.2 w := by
    simp only [o, part, map_one, map_zero, one_mul, zero_mul]; exact (sub_eq_self.2 RamanujanBound.rank_zero).symm
  suffices -∑ k, c k * (part ρ o.1 o.2 (ρ (w k)) / D) ≤ 0 by
    simpa only [top, neg_nonpos, ← mul_div_assoc, ← Finset.sum_div, le_div_iff₀ D0, zero_mul] using this
  have m0 (p) := (abs_nonneg _).trans (le h.exactOff_one p)
  have bdd (p) := sum fun k => le (h.exactOff (ow k)) p
  obtain z | big := (m0 o).eq_or_lt
  · simpa only [← z, mul_zero] using bdd o
  rw [← zero_mul (part ρ' o.1 o.2 1), ← div_le_iff₀ big]
  refine le_of_forall_pos_le_add fun δ δ0 => ?_
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt δ0 (∑ k, |c k| + 1)
  obtain ⟨⟨⟨x, ox⟩, a, oa⟩, p0, bad, even⟩ := exists_even (ι := Unit) m0 bdd (fun _ => le h.exactOff_one) big ε0
  dsimp only at p0 bad even
  have key (k) : |part ρ x a (ρ (w k)) / D / part ρ' x a 1 - part ρ' x a (ρ' (w k)) / part ρ' x a 1 * (part ρ x a 1 / D / part ρ' x a 1)| ≤ ε := by
    have d := (lies_prod (x := x) (y := a) |>.2 ⟨ox, oa⟩).apart (ow k) disjoint_compl_left
    obtain ⟨U, u, i, j⟩ := d.symm.exists_countable
    obtain ⟨g, fix, oz⟩ : ∃ g : GaussianFoundations.Laurent.Sym, g • (x, a) = (x, a) ∧ Lies Sᶜ (g • w k) := by
      obtain ⟨A, dA, oA⟩ := (i.apart j disjoint_compl_left).exists_frame
      obtain ⟨g', l⟩ := exists_smul_off A (s.union u)
      obtain ⟨g, fix, e⟩ := Frame.exists_perm₁ dA (l.apart j (disjoint_compl_left.mono_right Set.subset_union_right))
      refine ⟨g, fix, ((oA.image g).mono ?_).mono (Set.compl_subset_compl.2 (Set.subset_union_left (t := U)))⟩
      rw [← Set.range_comp]; exact Frame.lies_iff.1 (e ▸ l)
    have dz := prod_apart.1 (fix ▸ d.smul g : (x, a) ⫫ g • w k)
    obtain ⟨E, u, oE, dE⟩ := W.exists_units Bool s (x, a, g • w k)
    have cut {w} := h.part_cut (w := w) u oE dE ox oa oz dz.1 dz.2
    have := even (⟨_, lies_mul ox oz⟩, ⟨a, oa⟩) (⟨_, lies_mul (oE true true) ox⟩, ⟨_, lies_add (lies_mul (oE true true) oa) (lies_mul (oE true false) oz)⟩)
      (h'.part_cut u oE dE ox oa oz dz.1 dz.2 h'.exactOff_one)
      (by rw [mul_neg, ← neg_add, neg_inj, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by rw [cut (h.exactOff (ow k))]; ring) (fun _ => by rw [cut h.exactOff_one]; ring) ()
    rw [← h.part_smul (y := w k) fix, ← h'.part_smul (y := w k) fix]
    simpa only [part, map_mul, mul_one, (commute_map ρ dz.2).right_comm, (commute_map ρ' dz.2).right_comm] using this
  have up := sum key
  have : 0 ≤ part ρ x a 1 := h.rank_piece ox oa ▸ RamanujanBound.rank_nonneg _
  have low := mul_nonneg (div_nonneg (pos x a ox oa) p0.le) (by positivity : 0 ≤ part ρ x a 1 / D / part ρ' x a 1)
  simp only [mul_sub, Finset.sum_sub_distrib] at up
  simp only [Finset.sum_div, Finset.sum_mul, mul_div_assoc, mul_assoc] at low
  conv_rhs at bad => simp only [neg_div, Finset.sum_div, mul_div_assoc]
  linarith

variable {E V : Type} [AddCommGroup E] [Module ℚ E] {Y : Pads K E} {W : Words K 𝔄} {deg : V → Val E → ℝ} {M M' : Letter Y W S deg} {v : V}

end FormsAsCovers.Bound.Field
