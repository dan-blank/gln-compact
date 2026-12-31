import GaussianModel.Varieties.Jets.TaylorCoefficients
import GaussianModel.Varieties.Jets.ThickDiagonalColumns

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Jets
open RamanujanBound RamanujanBound.Variety Filter Module

variable (X : Variety Qbar) {S : Blocks} [e : Embedded X S]

theorem finrank_thick_sub : ∀ᶠ a : ℕ in atTop, ∀ b : ℕ, ∃ C : ℝ, ∀ z z' : Size S, z'.t ≤ z.t → ∀ v ∈ Set.Icc (a • z.t) (b • z.u), ∀ w ∈ Set.Icc (a • z.t) (b • z.u),
    (finrank Qbar (((X.prod X).O.sub (e.thick z'.t)).deg (e.unit v, e.unit w)) : ℝ) ≤
      finrank Qbar (((X.prod X).O.sub (e.thick z.t)).deg (e.unit v, e.unit w)) + C * z.vol * (z.rank - z'.rank) := by
  obtain ⟨N, D, ζ, W⟩ := exists_words X
  choose d le deg using W.deg
  filter_upwards [W.mem_thick] with a thick b
  refine (e.exists_finrank_le fun _ => (b + b + N : ℕ)).imp fun C size z z' l v hv w hw => ?_
  have lin (D : FirstVariableOperator X) (c : Qbar) (f) : D.hom (c • f) = c • D.hom f := by rw [Algebra.smul_def, Algebra.smul_def, ← FirstVariableOperator.map_mul, Map.Linear.commutes]; rfl
  let M (t) := ((X.prod X).O.sub (e.thick t)).deg (e.unit v, e.unit w)
  have fin (t) : Module.Finite Qbar (M t) := 
    have := Module.Finite.iff_fg.2 ((X.prod X).fg_deg (e.unit v, e.unit w))
    .of_injective (⟨⟨fun f => ⟨f.1.1, f.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : M t →ₗ[Qbar] (X.prod X).deg (e.unit v, e.unit w)) fun _ _ q => Subtype.ext (Subtype.ext congr(($q).1))
  let A (α : ↥(boundedMultiIndices z.t \ boundedMultiIndices z'.t)) := X.O.deg (e.unit (v + w + d α))
  let φ : M z'.t →ₗ[Qbar] ∀ α, A α := .pi fun α => ⟨⟨fun f => ⟨(D α).hom f.1.1, by simpa only [A, e.unit_plus] using! deg α _ _ f.2⟩, fun _ _ => Subtype.ext (map_add ..)⟩,
    fun c f => Subtype.ext <| lin (D α) c f.1.1⟩
  have mem (f : φ.ker) : f.1.1.1 ∈ e.thick z.t := thick z v hv.1 w hw.1 _ f.1.2 fun α m => by
    by_cases k : α ∈ boundedMultiIndices z'.t
    exacts [FirstVariableOperator.Kills.iSup (fun i r h => W.kills_of_mem k i r (Ideal.pow_right_mono (diag_le_affine e i) _ h)) _ f.1.1.2, congrArg Subtype.val (congrFun (LinearMap.mem_ker.1 f.2) ⟨α, Finset.mem_sdiff.2 ⟨m, k⟩⟩)]
  let ι : φ.ker →ₗ[Qbar] M z.t := ⟨⟨fun f => ⟨⟨_, mem f⟩, f.1.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have sum := φ.finrank_range_add_finrank_ker.ge.trans (add_le_add (φ.range.finrank_le.trans_eq (finrank_pi_fintype Qbar))
    (ι.finrank_le_finrank_of_injective fun _ _ q => Subtype.ext (Subtype.ext (Subtype.ext congr(($q).1.1)))))
  have each := Finset.sum_le_sum (s := .univ) fun α _ => show (finrank Qbar (A α) : ℝ) ≤ C * z.vol from size.2 z.u _ z.pos fun i => by
    have := add_le_add (add_le_add hv.2 hw.2) ((le α).trans (nsmul_le_nsmul_right (fun i => (mem_boundedMultiIndices.1 (Finset.mem_sdiff.1 α.2).1 i).le.trans (z.le i)) N))
    simp only [← add_smul] at this
    exact_mod_cast this i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, Finset.cast_card_sdiff fun _ m => mem_boundedMultiIndices.2 fun i => (mem_boundedMultiIndices.1 m i).trans_le (l i),
    z.card_boundedMultiIndices, z'.card_boundedMultiIndices] at each
  rify at sum
  linear_combination sum + each

theorem choose_le_add (d : ℕ) {u s t : ℕ} (l : s + t < u) : (s + t + d).choose d ≤ u ^ d ∧ u * (s + t + d).choose d ≤ u * (s + d).choose d + t * u ^ d := by
  have le (d) {s} (l : s < u) := (Nat.choose_add_le_add_one_pow s d).trans (Nat.pow_le_pow_left l d)
  refine ⟨le d l, ?_⟩
  obtain _ | d := d; simp
  induction t with
  | zero => simp
  | succ t ih =>
    have a := ih (by omega)
    rw [show s + t + (d + 1) = s + (t + 1) + d by ring] at a
    rw [← add_assoc _ d, Nat.choose_succ_succ']
    linear_combination a + u * le d l

theorem finrank_thick_le : ∀ᶠ a : ℕ in atTop, ∀ b : ℕ, ∃ C : ℝ, ∀ (z : Size S) (t : S.ι → ℕ) (ε : ℝ), 0 ≤ ε → t ≤ z.t → (∀ i, 0 < t i) → (∀ i, z.t i ≤ t i + ε * z.u i) →
    ∀ v ∈ Set.Icc (a • z.t) (b • z.u), ∀ w ∈ Set.Icc (a • z.t) (b • z.u),
      (finrank Qbar (((X.prod X).O.sub (e.thick t)).deg (e.unit v, e.unit w)) : ℝ) ≤
        finrank Qbar (((X.prod X).O.sub (e.thick z.t)).deg (e.unit v, e.unit w)) + C * ε * z.vol ^ 2 := by
  filter_upwards [finrank_thick_sub X] with a h b
  obtain ⟨C, h⟩ := h b
  refine ⟨|C| * Fintype.card S.ι, fun z t ε pos l p near v hv w hw => (h z ⟨z.u, t, p, l.trans z.le⟩ l v hv w hw).trans (add_le_add le_rfl ?_)⟩
  let r (t : S.ι → ℕ) (i) : ℝ := (t i - 1 + (S.factor i).d).choose (S.factor i).d
  have one (i) : r t i ≤ r z.t i ∧ r z.t i ≤ z.u i ^ (S.factor i).d ∧ r z.t i - r t i ≤ ε * z.u i ^ (S.factor i).d := by
    obtain ⟨s, q⟩ := Nat.exists_eq_add_of_le (l i)
    have := choose_le_add (S.factor i).d (u := z.u i) (s := t i - 1) (t := s) (by have : z.t i ≤ z.u i := z.le i; have := p i; omega)
    rw [show t i - 1 + s = z.t i - 1 by have := p i; omega] at this
    refine ⟨Nat.cast_le.2 (Nat.choose_le_choose _ (by omega)), by simp only [r]; exact_mod_cast this.1, le_of_mul_le_mul_left (a := (z.u i : ℝ)) ?_ (mod_cast z.pos i)⟩
    rify at this q
    linear_combination this.2 + (z.u i ^ (S.factor i).d : ℝ) * (near i - q)
  have all (s : Finset S.ι) : ∏ i ∈ s, r z.t i - ∏ i ∈ s, r t i ≤ s.card * ε * ∏ i ∈ s, (z.u i : ℝ) ^ (S.factor i).d := by
    induction s using Finset.induction with
    | empty => simp
    | insert i s n ih =>
      simp only [Finset.prod_insert n, Finset.card_insert_of_notMem n]
      have x := mul_le_mul (one i).2.2 (Finset.prod_le_prod₀ (s := s) (fun _ _ => Nat.cast_nonneg _) fun i _ => (one i).2.1) (by positivity) (by positivity)
      have y := mul_le_mul ih ((one i).1.trans (one i).2.1) (by positivity) (by positivity)
      push_cast; linear_combination x + y
  have le := Finset.prod_le_prod₀ (s := .univ) (fun _ _ => Nat.cast_nonneg _) fun i _ => (one i).1
  have := z.vol_pos
  simp only [Size.rank, Nat.cast_prod]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) this.le) (show _ ≤ Fintype.card S.ι * ε * z.vol from all .univ) (sub_nonneg.2 le) (by positivity)).trans_eq (by ring)

end GaussianVarieties.Jets
