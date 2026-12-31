import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Functoriality.SmallRank.Adeles.AdelicGroups.Embeddings
import Functoriality.SmallRank.Statements.SymplecticTransfer.GeneralLinearStatements
import Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
import Functoriality.SmallRank.Adeles.AdelicGroups.ProductFormula
section
open MeasureTheory Filter
noncomputable section
namespace SymplecticTransfer.IteratedFiniteDifferences
section alg
variable {X X' G G' : Type} [AddCommGroup X] [AddCommGroup X'] [AddCommGroup G] [AddCommGroup G']
def dl (Y : X) (f : X → G) : X → G := fun x => f (x + Y) - f x
def DD (l : List X) (f : X → G) : X → G := l.foldr dl f
@[simp] theorem iteratedDifference_nil (f : X → G) : DD [] f = f := rfl
end alg
end SymplecticTransfer.IteratedFiniteDifferences
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.IteratedFiniteDifferences
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F]
theorem norm_pow_ideal (v : Pl F) (e : ℕ) : ∀ b ∈ v.asIdeal ^ e, ‖toV v ((b : 𝓞 F) : F)‖ ≤ (qv v)⁻¹ ^ e := by
  induction e with
  | zero => intro b _; simpa using norm_toCompletion_integer_le_one b
  | succ e ih =>
    intro b hb
    rw [pow_succ] at hb
    refine Submodule.mul_induction_on hb (fun m hm k hk => ?_) fun x y hx hy => ?_
    · push_cast
      rw [map_mul, norm_mul, pow_succ]
      exact mul_le_mul (ih m hm) ((norm_lt_one_iff _).1 ((norm_toCompletion_lt_one_iff₂ k).2 hk)) (norm_nonneg _)
        (pow_pos (inv_residueCard_pos₂ v) _).le
    · push_cast
      rw [map_add]; exact norm_add_le_of_le_local hx hy
theorem exists_den (x : (v : Pl F) → Fv F v) (hx : ∀ᶠ v in cofinite, ‖x v‖ ≤ 1) :
    ∃ d : 𝓞 F, d ≠ 0 ∧ ∀ v, ‖toV v (d : F) * x v‖ ≤ 1 := by
  classical
  choose d hd0 hd using fun v : Pl F => exists_small v ‖x v‖
  let P := Set.Finite.toFinset hx
  refine ⟨∏ v ∈ P, d v, Finset.prod_ne_zero_iff.2 fun v _ => hd0 v, fun v => ?_⟩
  by_cases hv : v ∈ P
  · rw [← Finset.prod_erase_mul P d hv]
    push_cast
    rw [map_mul, norm_mul, norm_mul, mul_assoc]
    refine mul_le_one₀ ?_ (by positivity) (hd v)
    have := norm_toCompletion_integer_le_one (v := v) (∏ u ∈ P.erase v, d u)
    push_cast at this; exact this
  · rw [norm_mul]
    exact mul_le_one₀ (norm_toCompletion_integer_le_one _) (norm_nonneg _) (by simpa [P] using hv)
theorem strong_approx (x : (v : Pl F) → Fv F v) (hx : ∀ᶠ v in cofinite, ‖x v‖ ≤ 1)
    (T : Finset (Pl F)) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : F, (∀ v ∈ T, ‖x v - toV v q‖ ≤ ε) ∧ ∀ v ∉ T, ‖x v - toV v q‖ ≤ 1 := by
  classical
  obtain ⟨d, d0, hd⟩ := exists_den x hx
  have d0' : (d : F) ≠ 0 := by exact_mod_cast d0
  have dpos (v : Pl F) : 0 < ‖toV v (d : F)‖ := norm_pos_iff.2 ((map_ne_zero _).2 d0')
  have hfin : {v : Pl F | v.asIdeal ∣ Ideal.span {d}}.Finite :=
    Ideal.finite_factors (by simpa using d0)
  let T' := T ∪ hfin.toFinset
  have δpos (v : Pl F) : 0 < min ε 1 * ‖toV v (d : F)‖ := mul_pos (lt_min hε one_pos) (dpos v)
  choose a ha using fun v : Pl F => exists_int_approx (hd v) (δpos v)
  choose e he using fun v : Pl F => exists_pow_lt_of_lt_one (δpos v) (inv_residueCard_lt_one₂ v)
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := T') (fun v => v.asIdeal) e
    (fun v _ => v.prime) (fun v _ w _ h h' => h (HeightOneSpectrum.ext h')) fun v => a v.1
  have key (v : Pl F) : ‖x v - toV v ((y : F) / d)‖ * ‖toV v (d : F)‖ =
      ‖toV v (d : F) * x v - toV v (y : F)‖ := by
    rw [← norm_mul, sub_mul, ← map_mul, div_mul_cancel₀ _ d0', mul_comm]
  have h1 (v : Pl F) (hv : v ∈ T') : ‖x v - toV v ((y : F) / d)‖ ≤ min ε 1 := by
    refine le_of_mul_le_mul_right ?_ (dpos v)
    rw [key]
    have := (norm_pow_ideal v _ _ (hy v hv)).trans (he v).le
    push_cast at this
    rw [map_sub] at this
    simpa using norm_sub_le_of_le_local (ha v).le this
  refine ⟨y / d, fun v hv => (h1 v (Finset.mem_union_left _ hv)).trans (min_le_left _ _), fun v _ => ?_⟩
  by_cases hv : v ∈ T'
  · exact (h1 v hv).trans (min_le_right _ _)
  · have : ¬ ‖toV v (d : F)‖ < 1 := fun h => hv (Finset.mem_union_right _ (by
      simpa using (norm_toCompletion_lt_one_iff₂ d).1 h))
    have e1 : ‖toV v (d : F)‖ = 1 := le_antisymm (norm_toCompletion_integer_le_one d) (not_lt.1 this)
    have := key v
    rw [e1, mul_one] at this
    rw [this]; exact norm_sub_le_of_le_local (hd v) (norm_toCompletion_integer_le_one y)
variable [IsTotallyReal F] {S0 : Finset (Pl F)}
variable (F S0) in
abbrev AA := RR F S0 × Af F S0
variable (S0) in
def toAdeles : F →+* AA F S0 := (toSemilocalRing F S0).prod (toFiniteAdelesAway F S0)
def adeleFinitePart (x : AA F S0) : AA F S0 := ((0, x.1.2), x.2)
def adeleOfInfinitePart (x : InfinitePlace F → ℝ) : AA F S0 := ((x, 0), 0)
theorem continuous_adeleFinitePart : Continuous (adeleFinitePart : AA F S0 → _) := by unfold adeleFinitePart; fun_prop
theorem inf_add_fin (x : AA F S0) : adeleOfInfinitePart x.1.1 + adeleFinitePart x = x := by simp [adeleOfInfinitePart, adeleFinitePart]
theorem nhds_fin {N : Set (AA F S0)} (hN : N ∈ 𝓝 0) : ∃ (T : Finset (Pf F S0)) (ε : ℝ), 0 < ε ∧
    ∀ z : AA F S0, (∀ v, ‖z.1.2 v‖ ≤ ε) → (∀ v ∈ T, ‖finiteAdeleEval v z.2‖ ≤ ε) → (∀ v, ‖finiteAdeleEval v z.2‖ ≤ 1) →
      adeleFinitePart z ∈ N := by
  classical
  let V : Finset (Pf F S0) × ℕ → Set (AA F S0) := fun p =>
    Metric.closedBall (0 : RR F S0) (1 / (p.2 + 1 : ℝ)) ×ˢ
      ((IntegralFiniteAdeles₃ F S0 : Set (Af F S0)) ∩ ⋂ v ∈ p.1, {z | ‖finiteAdeleEval v z‖ ≤ 1 / (p.2 + 1 : ℝ)})
  have hc (p) : IsCompact (V p) := (isCompact_closedBall _ _).prod (isCompact_integralFiniteAdeles₃.inter_right
    (isClosed_biInter fun v _ => isClosed_le (continuous_finiteAdeleEval v).norm continuous_const))
  have hm : ∀ {a b : ℕ}, a ≤ b → 1 / (b + 1 : ℝ) ≤ 1 / (a + 1 : ℝ) := fun h =>
    Nat.one_div_le_one_div h
  have hmono : ∀ p p', p ≤ p' → V p' ⊆ V p := fun p p' h z hz => ⟨Metric.closedBall_subset_closedBall
      (hm h.2) hz.1, hz.2.1, Set.mem_iInter₂.2 fun v hv =>
        le_trans (show ‖finiteAdeleEval v z.2‖ ≤ _ from Set.mem_iInter₂.1 hz.2.2 v (h.1 hv)) (hm h.2)⟩
  obtain ⟨p, hp⟩ := exists_subset_nhds_of_isCompact' (V := V) (U := N)
    (fun p p' => ⟨p ⊔ p', hmono _ _ le_sup_left, hmono _ _ le_sup_right⟩) hc (fun p => (hc p).isClosed)
    <| mem_nhdsSet_iff_forall.2 fun z hz => by
      have z0 (r : ℝ) (h : ∀ k : ℕ, r ≤ 1 / (k + 1 : ℝ)) : r ≤ 0 :=
        ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat h
      have : z = 0 := Prod.ext
        (norm_le_zero_iff.1 (z0 _ fun k => by simpa using (Set.mem_iInter.1 hz (∅, k)).1))
        (finiteAdelesAway_ext fun v => by
          rw [Prod.snd_zero, map_zero]
          exact norm_le_zero_iff.1 (z0 _ fun k =>
            Set.mem_iInter₂.1 (Set.mem_iInter.1 hz ({v}, k)).2.2 v (by simp)))
      rwa [this]
  refine ⟨p.1, 1 / (p.2 + 1 : ℝ), by positivity, fun z h1 h2 h3 => hp ⟨?_, h3, Set.mem_iInter₂.2 h2⟩⟩
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le (by simp [adeleFinitePart]; positivity) ((pi_norm_le_iff_of_nonneg (by positivity)).2 h1)
theorem approx_fin {N : Set (AA F S0)} (hN : N ∈ 𝓝 0) (x : AA F S0) :
    ∃ q : F, adeleFinitePart (x - toAdeles S0 q) ∈ N := by
  classical
  obtain ⟨T, ε, hε, h⟩ := nhds_fin hN
  let x' : (v : Pl F) → Fv F v := fun v => if hv : v ∈ S0 then x.1.2 ⟨v, hv⟩ else finiteAdeleEval ⟨v, hv⟩ x.2
  have e1 (v : S0) : x' v.1 = x.1.2 v := dif_pos v.2
  have e2 (v : Pf F S0) : x' v.1 = finiteAdeleEval v x.2 := dif_neg v.2
  have hx : ∀ᶠ v in cofinite, ‖x' v‖ ≤ 1 := by
    refine (S0.finite_toSet.union ((eventually_norm_finiteAdeleEval_le_one x.2).image Subtype.val)).subset fun v hv => ?_
    by_cases h0 : v ∈ S0
    · exact Or.inl h0
    · exact Or.inr ⟨⟨v, h0⟩, by simpa [← e2] using hv, rfl⟩
  obtain ⟨q, h1, h2⟩ := strong_approx x' hx (S0 ∪ T.image Subtype.val) (lt_min hε one_pos)
  have e3 (v : Pf F S0) : finiteAdeleEval v (x - toAdeles S0 q).2 = x' v.1 - toV v.1 q := by
    rw [e2, Prod.snd_sub, map_sub]; rfl
  refine ⟨q, h _ (fun v => ?_) (fun v hv => ?_) fun v => ?_⟩
  · have := (h1 v.1 (Finset.mem_union_left _ v.2)).trans (min_le_left _ _)
    rw [e1] at this; exact this
  · rw [e3]
    exact (h1 v.1 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))).trans (min_le_left _ _)
  · rw [e3]
    by_cases hv : v.1 ∈ S0 ∪ T.image Subtype.val
    · exact (h1 _ hv).trans (min_le_right _ _)
    · exact h2 _ hv
theorem approx_cpt {N K : Set (AA F S0)} (hN : N ∈ 𝓝 0) (hK : IsCompact K) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ x ∈ K, ∃ q : F, adeleFinitePart (x - toAdeles S0 q) ∈ N ∧ ‖(x - toAdeles S0 q).1.1‖ ≤ B := by
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun q : F => {x | adeleFinitePart (x - toAdeles S0 q) ∈ interior N})
    (fun q => isOpen_interior.preimage (continuous_adeleFinitePart.comp (continuous_id.sub continuous_const)))
    fun x _ => Set.mem_iUnion.2 (approx_fin (interior_mem_nhds.2 hN) x)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := fun x => x.1.1) (by fun_prop)
  refine ⟨max B 0 + ∑ q ∈ t, ‖(toAdeles S0 q).1.1‖, by positivity, fun x hx => ?_⟩
  obtain ⟨q, hq, h⟩ := Set.mem_iUnion₂.1 (ht hx)
  refine ⟨q, interior_subset h, (norm_sub_le x.1.1 (toAdeles S0 q).1.1).trans (add_le_add
    ((hB x hx).trans (le_max_left _ _)) ?_)⟩
  exact Finset.single_le_sum (f := fun q => ‖(toAdeles S0 q).1.1‖) (fun _ _ => norm_nonneg _) hq
end SymplecticTransfer.IteratedFiniteDifferences
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.IteratedFiniteDifferences
open AdelicSymplecticBasics
variable {n : ℕ} (β : Blocks n) (c : Fin n)
section alg
variable {A B : Type} [CommRing A] [CommRing B]
def Reg (a b : Fin n) : Prop := β.blk a = β.blk b ∧ a ≤ c ∧ c < b
instance (a b : Fin n) : Decidable (Reg β c a b) := by unfold Reg; infer_instance
def blockMask₂ (X : Matrix (Fin n) (Fin n) A) : Matrix (Fin n) (Fin n) A :=
  of fun a b => if Reg β c a b then X a b else 0
variable {β c}
theorem blockMask_apply (X : Matrix (Fin n) (Fin n) A) (a b) :
    blockMask₂ β c X a b = if Reg β c a b then X a b else 0 := rfl
theorem blockMask_mul_blockMask (X Y : Matrix (Fin n) (Fin n) A) : blockMask₂ β c X * blockMask₂ β c Y = 0 := by
  ext a b
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [blockMask_apply, blockMask_apply]
  split_ifs with h h'
  · exact absurd h.2.2 (not_lt.2 h'.2.1)
  all_goals simp
theorem blockMask_map (f : A →+* B) (X : Matrix (Fin n) (Fin n) A) :
    (blockMask₂ β c X).map f = blockMask₂ β c (X.map f) := by
  ext a b; simp only [blockMask_apply, Matrix.map_apply]; split_ifs <;> simp
variable (β c) in
def uX (X : Matrix (Fin n) (Fin n) A) : GL (Fin n) A :=
  ⟨1 + blockMask₂ β c X, 1 - blockMask₂ β c X, by simp [mul_sub, add_mul, blockMask_mul_blockMask], by simp [sub_mul, mul_add, blockMask_mul_blockMask]⟩
theorem val_blockUnipotent (X : Matrix (Fin n) (Fin n) A) : (uX β c X).val = 1 + blockMask₂ β c X := rfl
theorem uX_inv_val_eq_one_sub (X : Matrix (Fin n) (Fin n) A) : ((uX β c X)⁻¹).val = 1 - blockMask₂ β c X := rfl
theorem map_blockUnipotent (f : A →+* B) (X : Matrix (Fin n) (Fin n) A) :
    GeneralLinearGroup.map f (uX β c X) = uX β c (X.map f) := Units.ext (by
  rw [val_blockUnipotent, ← blockMask_map]
  show (1 + blockMask₂ β c X).map f = _
  rw [Matrix.map_add _ (map_add f), Matrix.map_one _ (map_zero f) (map_one f)])
theorem continuous_blockUnipotent₃ [TopologicalSpace A] [IsTopologicalRing A] :
    Continuous (uX β c : Matrix (Fin n) (Fin n) A → _) := by
  have h (a b) : Continuous fun X : Matrix (Fin n) (Fin n) A => blockMask₂ β c X a b := by
    simp only [blockMask_apply]; split_ifs
    exacts [continuous_id.matrix_elem a b, continuous_const]
  exact cont_gl (fun a b => continuous_const.add (h a b)) fun a b => continuous_const.sub (h a b)
def cut (β : Blocks n) (c c' : Fin n) (h : c < c') (h' : β.blk c = β.blk c') : Blocks n where
  r := β.r + 1
  blk a := if a ≤ c then (β.blk a).castSucc else (β.blk a).succ
  mono a b hab := by
    have := β.mono hab
    rw [Fin.le_def] at this hab ⊢
    dsimp only
    split_ifs with h1 h2 <;> simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
  surj i := by
    rcases lt_trichotomy (i : ℕ) (β.blk c) with hi | hi | hi
    · obtain ⟨a, ha⟩ := β.surj ⟨i, hi.trans (β.blk c).2⟩
      have : a ≤ c := le_of_not_gt fun hh => by
        have := β.mono hh.le; rw [ha, Fin.le_def] at this; simp at this; omega
      exact ⟨a, by simp [this, ha]⟩
    · exact ⟨c, Fin.ext (by simp [hi])⟩
    · by_cases h2 : (i : ℕ) = β.blk c + 1
      · exact ⟨c', Fin.ext (by simp [not_le.2 h, h2, h'])⟩
      · obtain ⟨a, ha⟩ := β.surj ⟨i - 1, by have := i.2; omega⟩
        have : ¬ a ≤ c := fun hh => by
          have := β.mono hh; rw [ha, Fin.le_def] at this; simp at this; omega
        exact ⟨a, Fin.ext (by simp [this, ha]; omega)⟩
end alg
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
variable {β c}
end SymplecticTransfer.IteratedFiniteDifferences
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.IteratedFiniteDifferences
open AdelicSymplecticBasics
variable {n : ℕ} {β : Blocks n} {c : Fin n}
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
variable {μ : Measure (GL (Fin n) (RR F S0))} [μ.IsHaarMeasure] {Φ : AdelicGL F S0 (Fin n) → ℂ}
  {η : GL (Fin n) (RR F S0) → ℂ}
theorem ad_inv {t : Fin n → ℝ} {a : AdelicGL F S0 (Fin n)} (h : IsArchimedeanDiagonal t a) :
    (a.1⁻¹).val = diagonal fun i => ((fun _ => Real.exp (-t i)), 1) :=
  Units.inv_eq_of_mul_eq_one_right (by
    rw [h.2, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
    exact Prod.ext (funext fun w => by simp [← Real.exp_add]) (mul_one _))
end SymplecticTransfer.IteratedFiniteDifferences
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.IteratedFiniteDifferences
open AdelicSymplecticBasics
variable {n : ℕ} {β : Blocks n}
section comb
def Adj (β : Blocks n) (a b : Fin n) : Prop := (a : ℕ) + 1 = b ∧ β.blk a = β.blk b
theorem chain {t : Fin n → ℝ} {x : ℝ} (h : ∀ a b, Adj β a b → x ≤ t a - t b) (d : ℕ) :
    ∀ a b : Fin n, (a : ℕ) + d = b → β.blk a = β.blk b → d * x ≤ t a - t b := by
  induction d with
  | zero => intro a b e _; rw [show a = b from Fin.ext e]; simp
  | succ d ih =>
    intro a b e e'
    let m : Fin n := ⟨a + d, by have := b.2; omega⟩
    have h1 : β.blk a = β.blk m := le_antisymm (β.mono (by simp [m, Fin.le_def]))
      (e' ▸ β.mono (by simp only [m, Fin.le_def]; omega))
    have h2 := ih a m rfl h1
    have h3 := h m b ⟨e, h1 ▸ e'⟩
    push_cast; linarith
theorem chain' {t : Fin n → ℝ} {x : ℝ} (hx : 0 ≤ x) (h : ∀ a b, Adj β a b → -x ≤ t a - t b) {a b : Fin n}
    (hab : a ≤ b) (e : β.blk a = β.blk b) : -(n * x) ≤ t a - t b := by
  have := chain h (b - a) a b (by rw [Fin.le_def] at hab; omega) e
  have h2 : (((b : ℕ) - a : ℕ) : ℝ) ≤ n := by exact_mod_cast (by have := b.2; omega : (b : ℕ) - a ≤ n)
  nlinarith
theorem abs_le_of {t : Fin n → ℝ} {T D : ℝ} (hT : 0 ≤ T) (hD0 : 0 ≤ D)
    (h : ∀ a b, Adj β a b → |t a - t b| ≤ T) (hD : ∀ i, |∑ b : β.B i, t b.1| ≤ D) (a : Fin n) :
    |t a| ≤ D + n * T := by
  have h1 {a b : Fin n} (hab : a ≤ b) (e : β.blk a = β.blk b) : |t a - t b| ≤ n * T := by
    have h2 := chain' (t := t) hT (fun a b e => (abs_le.1 (h a b e)).1) hab e
    have h3 := chain' (t := fun a => -t a) hT (fun a b e => by linarith [(abs_le.1 (h a b e)).2]) hab e
    exact abs_le.2 ⟨h2, by linarith⟩
  have h2 (b : β.B (β.blk a)) : |t a - t b.1| ≤ n * T := by
    rcases le_total a b.1 with e | e
    · exact h1 e b.2.symm
    · rw [abs_sub_comm]; exact h1 e b.2
  have h3 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (s := Finset.univ) fun b _ => h2 b)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at h3
  set m : ℝ := (((Finset.univ : Finset (β.B (β.blk a))).card : ℕ) : ℝ)
  have hm : 1 ≤ m := Nat.one_le_cast.2 (Finset.card_pos.2 ⟨⟨a, rfl⟩, Finset.mem_univ _⟩)
  have h4 := abs_le.1 (hD (β.blk a))
  have h5 := abs_le.1 h3
  refine abs_le.2 ⟨?_, ?_⟩ <;> refine le_of_mul_le_mul_left ?_ (one_pos.trans_le hm) <;> nlinarith
theorem reg_ge {t : Fin n → ℝ} {x : ℝ} (hx : 0 ≤ x) (h : ∀ a b, Adj β a b → -x ≤ t a - t b) {c c' : Fin n}
    (hc : Adj β c c') (a b : Fin n) (r : Reg β c a b) : t c - t c' - 2 * n * x ≤ t a - t b := by
  have e1 : β.blk a = β.blk c := le_antisymm (β.mono r.2.1) (r.1 ▸ β.mono r.2.2.le)
  have h1 := chain' hx h r.2.1 e1
  have h2 := chain' hx h (a := c') (b := b) (by have := r.2.2; have := hc.1; rw [Fin.le_def]; omega)
    (hc.2.symm.trans (e1.symm.trans r.1))
  linarith
end comb
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
end SymplecticTransfer.IteratedFiniteDifferences
end
end
