import GaussianModel.FormsAsCovers.Boundary.FinitePlaceVanishing.WeightedCycleDegree

noncomputable section
namespace FormsAsCovers.Boundary.FinitePlaceVanishing
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Tests Support Half Finset Filter
open FormsAsCovers.Tests.Sheaves (thick_liesOn thick_top)
variable {n k : ℕ} {P Λ : Type} {S : Support P n} {u v e g g' B Z ψ H : P → ℝ} {O : Set P}

variable (S) in
def deep (e : P → ℝ) : Filter P where
  sets := {U | ∃ Z, Small S.chain Z ∧ ∀ p, |Z p| < e p → p ∈ U}
  univ_sets := ⟨0, .zero, by simp⟩
  sets_of_superset := fun ⟨Z, s, h⟩ l => ⟨Z, s, fun p q => l (h p q)⟩
  inter_sets := fun ⟨Z, s, h⟩ ⟨W, t, k⟩ => ⟨_, s.abs.add t.abs, fun p (q : |(|Z p| + |W p|)| < _) => ⟨h p (by grind), k p (by grind)⟩⟩

theorem deep_gt (s : Small S.chain Z) : ∀ᶠ p in deep S e, Z p < e p := ⟨Z, s, fun _ => (le_abs_self _).trans_lt⟩

theorem small_of_deep {C} (b : ∀ p, |u p| ≤ C * e p) (o : 0 ≤ e) : (∀ᶠ p in deep S e, u p = 0) → Small S.chain u := fun ⟨Z, s, h⟩ =>
  (s.smul C).of_le fun p => (lt_or_ge |Z p| (e p)).elim (fun l => by rw [show u p = 0 from h p l, abs_zero]; exact abs_nonneg _) fun l =>
    (b p).trans (by simpa using mul_le_mul (le_abs_self C) l (o p) (abs_nonneg C))

variable [Divisors P] [PseudoMetricSpace Λ] {π : Patch (allPlaces P) k Λ}

variable (S π) in
def Splits {κ : Type} (ρ : P → κ) : Prop := ∀ y, S.IsDiv ({p | ρ p = y}.indicator 1 * π.e)

theorem Splits.prod {κ κ' : Type} {ρ : P → κ} {ρ' : P → κ'} (a : Splits S π ρ) (b : Splits S π ρ') : Splits S π fun p => (ρ p, ρ' p) := fun ⟨x, y⟩ => by
  convert (a x).inf (b y) using 1
  ext p; by_cases h : ρ p = x <;> by_cases k : ρ' p = y <;> simp [h, k, show 0 ≤ π.e p from π.isLabel.nonneg p]

theorem splits_unit : Splits S π fun _ => () := fun _ => by simpa using (on_e (π := π)).1

variable (S π) in
def addressed : Subalgebra ℝ (P → ℝ) where
  carrier := {g | (∃ C, ∀ p, |g p| ≤ C) ∧ ∃ (κ : Type) (_ : Fintype κ) (ρ : P → κ) (w : κ → Weight Λ), Splits S π ρ ∧ ∀ᶠ p in deep S π.e, g p = w (ρ p) (π.label p)}
  add_mem' := fun ⟨⟨_, a⟩, _, _, _, w, s, x⟩ ⟨⟨_, b⟩, _, _, _, v, t, y⟩ => ⟨⟨_, fun p => (abs_add_le ..).trans (add_le_add (a p) (b p))⟩,
    _, inferInstance, _, fun z => w z.1 + v z.2, s.prod t, (x.and y).mono fun _ h => by simp [h]⟩
  mul_mem' := fun ⟨⟨_, a⟩, _, _, _, w, s, x⟩ ⟨⟨_, b⟩, _, _, _, v, t, y⟩ => ⟨⟨_, fun p => norm_mul_le_of_le (α := ℝ) (a p) (b p)⟩,
    _, inferInstance, _, fun z => w z.1 * v z.2, s.prod t, (x.and y).mono fun _ h => by simp [h]⟩
  algebraMap_mem' r := ⟨⟨|r|, fun _ => le_rfl⟩, _, inferInstance, _, fun _ => .const r, splits_unit, by simp⟩

theorem addressed_of_labelled : g ∈ labelled π → g ∈ addressed S π
  | ⟨b, w, e⟩ => ⟨b, _, inferInstance, _, fun _ => w, splits_unit, (deep_gt .zero).mono e⟩

theorem small_of_eq (a : ∃ C, ∀ p, |g p| ≤ C) (t : g' ∈ tame S π) (h : g =ᶠ[deep S π.e] g') : Small S.chain ((g - g') * π.e) := by
  obtain ⟨C, a⟩ := a
  obtain ⟨D, -, b⟩ := (sum_induction (s := univ) _ (IsBoundedDivisor S π) (fun _ _ => .add) (.of_le (zero_mem _) le_rfl π.isLabel.nonneg) fun x _ => t x).2
  rw [← mul_sum, sum_part] at b
  refine small_of_deep (C := C + D) (fun p => ?_) π.isLabel.nonneg (h.mono fun _ h => by simp [h])
  have : 0 ≤ π.e p := π.isLabel.nonneg p
  grw [sub_mul, Pi.sub_apply, abs_sub, b, Pi.mul_apply, abs_mul, a, abs_of_nonneg this, add_mul]

theorem sum_colours {κ : Type} [Fintype κ] {ρ : P → κ} (w : κ → Weight Λ) {p} (q : 0 < π.e p) :
    (∑ y, ofWeight π (w y) * (ψ * {p | ρ p = y}.indicator 1) : P → ℝ) p = ψ p * w (ρ p) (π.label p) := by
  classical simp [ofWeight, q, Set.indicator_apply, mul_comm]

theorem tame_of_addressed : g ∈ addressed S π → g ∈ tame S π := by
  intro ⟨⟨C, b⟩, κ, _, ρ, w, s, e⟩ x
  have t := (tame S π).sum_mem (t := univ) fun y _ => tame_mul (ofWeight_mem π (w y)) (tame_mul ((isWeights π).const 1) (tame_indicator (s y)))
  have z := small_of_eq ⟨C, b⟩ t ((e.and (deep_gt .zero)).mono fun p h => by rw [sum_colours w h.2, one_mul, h.1])
  have le (p) : |part π x p| ≤ π.e p := (abs_of_nonneg (part_nonneg x p)).trans_le ((part_le x p).trans inf_le_left)
  refine ⟨?_, |C|, abs_nonneg _, fun p => norm_mul_le_of_le (α := ℝ) ((b p).trans (le_abs_self C)) (le p)⟩
  refine add_sub_cancel _ (g * part π x) ▸ (t x).1.add (.of_small (z.of_le fun p => ?_))
  rw [← sub_mul]; simp only [Pi.mul_apply, abs_mul]; exact mul_le_mul_of_nonneg_left ((le p).trans (le_abs_self _)) (abs_nonneg _)

variable (S π) in
structure IsBand (B ψ Z : P → ℝ) (O : Set P) : Prop where
  div : IsDivisor B
  nonneg : 0 ≤ B
  vertical : S.Vertical {B}
  weight : ψ ∈ labelled π
  mem (p) : ψ p ∈ Set.Icc 0 1
  small : Small S.chain Z
  ge (p) : ψ p * π.e p ≤ B p + Z p
  le : ∀ p ∈ O, 0 < π.e p → B p ≤ ψ p * π.e p + π.main p + Z p

variable {ι : Type*} {F : Filter ι} [CountableInterFilter F] (A : Family S F) (h : IsBand S π B ψ Z O) (V : S.Proper {π.e})

include h V

end FormsAsCovers.Boundary.FinitePlaceVanishing
