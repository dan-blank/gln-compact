import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.LimitModels.PencilQuotients
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.LimitModels.ComplexTransfer

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Far.Lift.Worlds
open CategoryTheory Limits RamanujanBound FormsAsCovers.Language GenericFibreTheory.Rational Filter Topology
open FormsAsCovers.Bound.Flat (Values)
open Words (Onto Layout)
open scoped NNReal

variable {V V' V'' : Values} {s s' : ℝ≥0} {γ δ η η' : ℝ}

section
variable {A : Type} {C : ℝ≥0} {X : Words.Ops A V} {Y : Words.Ops A V'}

theorem eventually_onto (h : Onto .univ δ ((s : ℝ) • X.type) Y.type) : ∀ᶠ W : LimitModel in valueSystemUltrafilter, ∃ φ : (W.ops V s).obj X.spaces ⟶ (W.ops V' 1).obj Y.spaces,
    len (cokernel φ) ≤ δ ∧ isoError φ ≤ s * X.space.len - Y.space.len + 2 * δ := by
  filter_upwards [eventually_hom (X := X.spaces) (Y := Y.spaces) (s := s) (s' := 1) (η := s * X.space.len - Y.space.len + δ) fun p => by
    have := h p; rw [typeOf_spaces, typeOf_spaces]; simp at this ⊢; linarith, eventually_unit V s, eventually_unit V' 1] with W ⟨φ, l⟩ a b
  refine ⟨φ, ?_⟩
  rw [isoError_eq, len_cokernel, Ops.rank_eq]
  simp only [Ops.len_eq, len_obj (W.J V s), len_obj (W.J V' 1), a, b, len_toSpace, NNReal.coe_one] at l ⊢
  constructor <;> linarith

theorem eventually_near (h : Words.Near .univ δ ((s : ℝ) • X.type) Y.type) :
    ∀ᶠ W : LimitModel in valueSystemUltrafilter, ∃ φ : (W.ops V s).obj X.spaces ⟶ (W.ops V' 1).obj Y.spaces, isoError φ ≤ 3 * δ :=
  (eventually_onto h.1).mono fun _ ⟨φ, _, _⟩ => ⟨φ, by have := h.2; simp at this; linarith⟩

theorem Family.le_of_onto (f : Family A C) (h : Onto .univ δ ((s : ℝ) • X.type) Y.type) : f.limit.c V' Y.spaces ≤ s * f.limit.c V X.spaces + C * δ :=
  le_of_tendsto_of_tendsto (f.tendsto_one V' _) ((f.tendsto V s _).add_const _) <| (eventually_onto h).mono fun W ⟨φ, l, _⟩ =>
    ((f.sylvester W.U).le_add φ).trans (add_le_add le_rfl ((f.le ..).trans (mul_le_mul_of_nonneg_left l C.2)))

end

variable {G B S K Λ Γ : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  [NeZero r] {𝔸 : Axes 𝒜 r} {A : Rich 𝔸} [Fintype K] {𝓐 : Set (FreeRing (Sym A))}

variable (A) in
structure Part : Type 1 where
  D : Support A
  t (V : Values) : 𝔸.Mod V.R → ℝ
  test (V : Values) : D.IsTest (t V)

namespace Part
variable (P P' : Part A) {F : 𝔸.Mod V.R} {Z : Ops (Sym A) (Spaces V.R)}

def family : Family (Sym A) (.mk (huge r) huge_pos.le) := ⟨fun V => P.D.length (P.t V), fun V => (P.test V).isSylvester, fun V => (P.test V).length_le⟩

def expectedLength (F : 𝔸.Mod V.R) : ℝ := (charge P.D.h F).re + limitTest P.t V F

theorem abs_le (n : P.D.Near Z.e F η) : |P.family.limit.c V Z - P.expectedLength F| ≤ huge r * η :=
  le_of_tendsto ((P.family.tendsto_one V Z).sub ((tendsto_test P.test n.has).const_add _)).abs <| (eventually_copy F).mono fun W c => by
    simpa only [charge, c.chi, NNReal.coe_one, one_mul, family] using (c.near n).abs_le (P.test W.U)

theorem below {μ} (eq : P'.D = P.D) (pos : 0 ≤ μ) (le : ∀ V Y, P.D.Has Y → P.t V Y + huge r * μ * lean P.D.h Y ≤ P'.t V Y + μ * Transport.size P.D.h Y) :
    P.family.Below P'.family := fun V _ _ u => by simpa only [family, eq] using (P.test V).rank_le (eq ▸ P'.test V) pos (le V) u

variable (Z η) in
structure Holds (β : Bridge A) (T : ∀ V : Values, 𝔸.Mod V.R → ℝ) (w : ℝ) : Prop where
  eq : P.D.h = β.h
  close (V : Values) {Y} : P.D.Has Y → Inv β.charts Y → β.far.Has Y → |P.t V Y - T V Y| ≤ w * Transport.size P.D.h Y
  near : ∃ F, Nonempty ((β.joint P.D eq).Near Z.e F η) ∧ β.far.Has F ∧ w * Transport.size P.D.h F ≤ η

end Part

variable (P P' : K → Part A) (w : K → Λ → ℤ) {F : K → 𝔸.Mod V.R} {Z : Words.Ops (Sym A) V} {Z' : Words.Ops (Sym A) V'}

abbrev ruleOf : Words.Rule (Sym A) Λ := rule (P · |>.family) w

theorem ruleOf_C : (ruleOf P w).C = Fintype.card K * huge r := NNReal.coe_mul ..

theorem len_eq_zero (z : Z.op .row = 0) : (ruleOf P w).len Z = 0 := (rule_len ..).trans <| Finset.sum_eq_zero fun k _ => ((P k).family.limit.nonneg _).antisymm' <|
  le_of_tendsto' ((P k).family.tendsto_one V _) fun W => (Rule.size_le_len (s := (P k).D.rule _) ((P k).test W.U).cls _).trans <| by
    change _ * len (cokernel (𝟙 _ - (W.J V 1).map (spaceMap (Z.op .row)))) ≤ _; simp [len_cokernel, z]

theorem abs_len_le (n : ∀ k, (P k).D.Near Z.spaces.e (F k) η) : |(ruleOf P w).len Z - ∑ k, (P k).expectedLength (F k)| ≤ (ruleOf P w).C * η := by
  grw [rule_len, ← Finset.sum_sub_distrib, Finset.abs_sum_le_sum_abs, Finset.sum_le_sum fun k _ => (P k).abs_le (n k), ruleOf_C]; simp [mul_assoc]

theorem len_le_of_near {X : Words.Ops (Sym A) V'} {Y : Words.Ops (Sym A) V''} {N : ℝ} (n : ∀ k, (P k).D.Near Z.spaces.e (F k) η) (pos : 0 ≤ N)
    (onto : Onto .univ 0 (N • Z.type) Y.type) (near : Words.Near .univ δ X.type Y.type) :
    (ruleOf P w).len X ≤ (ruleOf P w).len Y + (ruleOf P w).C * (2 * (N * η) + 3 * δ) := by
  refine ge_of_tendsto (x := 𝓝[>] N) ((((((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const η).const_mul 2).add_const _).const_mul _).const_add _)
    (eventually_nhdsWithin_of_forall fun N (l : _ < N) => ?_)
  replace onto : Onto .univ 0 (N • Z.type) Y.type := fun p => by
    have := onto p; have _ : Z.type p ≤ _ := Z.space.dim_le _; simp at this ⊢; nlinarith
  replace pos := pos.trans_lt l
  lift N to ℝ≥0 using pos.le
  rw [rule_len, rule_len, ruleOf_C, mul_assoc, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => le_of_tendsto_of_tendsto ((P k).family.tendsto_one V' _) (((P k).family.tendsto_one V'' _).add_const _) ?_
  filter_upwards [eventually_onto onto, eventually_near (X := X) (Y := Y) (δ := δ) (s := 1) (by simpa), eventually_copy (F k) N (NNReal.coe_pos.1 pos).ne'] with W ⟨q, z, _⟩ ⟨φ, l⟩ c
  have := Preadditive.epi_of_isZero_cokernel q (len_eq_zero_iff.1 (z.antisymm (len_nonneg _)))
  have := huge_pos (r := r)
  grw [← l]; exact length_le_of_epi ((P k).test _) (c.near (n k)) q φ

end FormsAsCovers.Summit.Far.Lift.Worlds
