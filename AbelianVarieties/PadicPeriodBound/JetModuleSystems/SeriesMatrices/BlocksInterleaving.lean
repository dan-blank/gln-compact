import AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.OperatorAlgebra

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MvPolynomial Module Vl
open MumfordTateTateForms.N (mx)
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {b : Base} {V : Type} [Fintype V] {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} {ι ι' κ κ' μ ν ν' : ExponentialSizeIndexSets b}
  {a a' a'' : MonomialBoxLevel b V} (S : Sys W b k)
def IsAlmostBijective (ι κ : ExponentialSizeIndexSets b) (f : ∀ j, ι.ι j → κ.ι j) : Prop := (∀ᶠ j in (b.U : Filter ℕ), Function.Injective (f j)) ∧ ι.Sim κ
theorem IsAlmostBijective.qi {f} (h : IsAlmostBijective ι κ f) : IsQuasiIsomorphism₂ (k := k) fun j => mx _ (f j) := .mx h.1 h.2
theorem IsAlmostBijective.of {f : ∀ j, ι.ι j → κ.ι j} (g : ∀ j, κ.ι j → ι.ι j) (l : ∀ j x, g j (f j x) = x) (r : ∀ j x, f j (g j x) = x) : IsAlmostBijective ι κ f :=
  ⟨.of_forall fun j => Function.LeftInverse.injective (l j), .of_eq (.of_forall fun j => card_congr ⟨_, _, l j, r j⟩)⟩
theorem IsAlmostBijective.id : IsAlmostBijective ι ι fun _ x => x := .of (fun _ x => x) (fun _ _ => rfl) fun _ _ => rfl
theorem IsAlmostBijective.comp {f g} (h' : IsAlmostBijective κ μ g) (h : IsAlmostBijective ι κ f) : IsAlmostBijective ι μ fun j x => g j (f j x) := ⟨(h'.1.and h.1).mono fun _ a => a.1.comp a.2, h.2.trans h'.2⟩
theorem IsAlmostBijective.map {f g} (h : IsAlmostBijective ι κ f) (h' : IsAlmostBijective ν ν' g) : IsAlmostBijective (ι.mul ν) (κ.mul ν') fun j x => (f j x.1, g j x.2) :=
  ⟨(h.1.and h'.1).mono fun _ a => a.1.prodMap a.2, h.2.mul h'.2⟩
theorem IsAlmostBijective.sw : IsAlmostBijective ((ι.mul μ).mul ν) ((ι.mul ν).mul μ) fun _ x => ((x.1.1, x.2), x.1.2) := .of (fun _ x => ((x.1.1, x.2), x.1.2)) (fun _ _ => rfl) fun _ _ => rfl
theorem IsAlmostBijective.swap : IsAlmostBijective (ι.mul ν) (ν.mul ι) fun _ x => (x.2, x.1) := .of (fun _ x => (x.2, x.1)) (fun _ _ => rfl) fun _ _ => rfl
theorem IsAlmostBijective.assoc : IsAlmostBijective ((ι.mul μ).mul ν) (ι.mul (μ.mul ν)) fun _ x => (x.1.1, x.1.2, x.2) := .of (fun _ x => ((x.1, x.2.1), x.2.2)) (fun _ _ => rfl) fun _ _ => rfl
theorem IsAlmostBijective.assoc' : IsAlmostBijective (ι.mul (μ.mul ν)) ((ι.mul μ).mul ν) fun _ x => ((x.1, x.2.1), x.2.2) := .of (fun _ x => (x.1.1, x.1.2, x.2)) (fun _ _ => rfl) fun _ _ => rfl
theorem operator_indexMatrix {f g} (h' : IsAlmostBijective κ μ g) (h : IsAlmostBijective ι κ f) (x) :
    S.op (fun j => mx _ (g j)) (S.op (fun j => mx _ (f j)) x) = S.op (fun j => mx _ fun y => g j (f j y)) x := by
  rw [← S.op_mul _ _ h'.qi h.qi]; simp only [functionMatrix_mul]; rfl
theorem op_id (x : S.X ι) : S.op (fun _ => mx _ fun y => y) x = x := by simp only [functionMatrix_id₂, S.op_one]
theorem copy_operator_comm {θ : Mat k κ ι} (q : IsQuasiIsomorphism₂ θ) (ρ : RenamingFamily ν) (x) :
    S.cp ρ (S.op θ x) = S.op (ι := ι.mul ν) (κ := κ.mul ν) (fun j => θ j ⊗ₖ (1 : Matrix (ν.ι j) _ _)) (S.cp ρ x) :=
  (S.copies_operator_compat ρ ρ θ _ q .one (.of_forall fun _ _ _ n => by rw [by_contra fun e => n (one_apply_ne e)]) x).symm
theorem copy_eq_copyOperator (ρ : RenamingFamily ν) (x : S.X ι) : S.cp ρ x = cop S (κ := ι.mul ν) ν (fun _ y => y) ρ x := (op_id S _).symm
section
variable {f : ∀ j, ι.ι j × ν.ι j → κ.ι j} (h : IsAlmostBijective (ι.mul ν) κ f) (ρ : RenamingFamily ν)
include h
theorem cop_iso : Iso (cop S ν f ρ) :=
  have p := S.op_iso _ (h.qi (k := k)); have q := S.cp_iso (ι := ι) ρ
  ⟨p.1.comp q.1, fun c x => by rw [cop, q.2.1, p.2.1]; rfl, fun x y => by rw [cop, q.2.2, p.2.2]; rfl⟩
theorem op_cop {f'} (h' : IsAlmostBijective (ι'.mul ν) κ' f') {θ : Mat k ι' ι} {θ' : Mat k κ' κ} (q : IsQuasiIsomorphism₂ θ) (q' : IsQuasiIsomorphism₂ θ') (n : IsNearMatrix (ι := ι.mul ν)
    (fun j => θ' j * mx (k j) (f j)) fun j => mx (k j) (f' j) * θ j ⊗ₖ (1 : Matrix (ν.ι j) _ _)) (x) :
    S.op θ' (cop S ν f ρ x) = cop S ν f' ρ (S.op θ x) := by
  rw [cop, cop, copy_operator_comm S q]; exact op_comm S q' h.qi h'.qi (q.kron .one) n _
theorem copies_reindex {g} (h' : IsAlmostBijective μ ι g) (x) : cop S ν f ρ (S.op (fun j => mx _ (g j)) x) = cop S ν (fun j y => f j (g j y.1, y.2)) ρ x := by
  rw [cop, copy_operator_comm S h'.qi]; simp only [functionMatrix_kronecker]; exact operator_indexMatrix S h (h'.map .id) _
theorem cop_cop {f'} (h' : IsAlmostBijective (κ.mul ν') μ f') (ρ' x) : cop S ν' f' ρ' (cop S ν f ρ x) =
    cop S (ν.mul ν') (fun j y => f' j (f j (y.1, y.2.1), y.2.2)) (fun j q => ρ' j q.2 * ρ j q.1) x := by
  rw [cop.eq_1 S ν, copies_reindex S h' _ h, cop, cop, ← S.cp_cp]
  exact (operator_indexMatrix S (h'.comp ((h.map .id).comp .assoc')) .assoc _).symm
theorem cop_eq {f' ρ'} (h' : IsAlmostBijective (ι.mul ν') κ f') (e : ∀ j, ν.ι j → ν'.ι j)
    (z : ∀ᶠ j in (b.U : Filter ℕ), ∀ q, ρ j q = ρ' j (e j q) ∧ ∀ i, f j (i, q) = f' j (i, e j q)) (x) : cop S ν f ρ x = cop S ν' f' ρ' x := by
  have c : IsAlmostBijective ν ν' e := ⟨(h.1.and z).mono fun j z q q' l => congrArg Prod.snd (z.1 (a₁ := (Classical.arbitrary _, q)) (a₂ := (_, q'))
    (by rw [(z.2 q).2, (z.2 q').2, l])), sim_of (IsAlmostBijective.swap.2.trans ((h.2.trans h'.2.symm).trans IsAlmostBijective.swap.2))⟩
  have := S.copies_operator_compat ρ ρ' _ _ .one c.qi (z.mono fun j z q' q n => by rw [(z q).1, show q' = e j q from by_contra fun u => n (if_neg u)]) x
  rw [S.op_one] at this
  rw [cop, cop, ← this, ← S.op_mul _ _ h'.qi (IsQuasiIsomorphism₂.one.kron c.qi)]
  refine congrFun (op_congr S h.qi (z.mono fun j z => ?_)).symm _
  ext y ⟨i, q⟩; simp [mx, mul_apply, Fintype.sum_prod_type, one_apply, (z q).2]
theorem cop_comm {g f' g'} (ρ' : RenamingFamily ν') (p : IsAlmostBijective (κ.mul ν') μ g) (h' : IsAlmostBijective (ι.mul ν') κ' f') (p' : IsAlmostBijective (κ'.mul ν) μ g')
    (z : ∀ᶠ j in (b.U : Filter ℕ), ∀ q q', Commute (ρ' j q') (ρ j q) ∧ ∀ i, g j (f j (i, q), q') = g' j (f' j (i, q'), q)) (x) :
    cop S ν' g ρ' (cop S ν f ρ x) = cop S ν g' ρ (cop S ν' f' ρ' x) := by
  rw [cop_cop S h _ p, cop_cop S h' _ p']
  exact cop_eq S (p.comp ((h.map .id).comp .assoc')) _ (p'.comp ((h'.map .id).comp .assoc')) (fun _ q => (q.2, q.1)) (z.mono fun _ z q => by exact ⟨(z q.1 q.2).1.eq, (z q.1 q.2).2⟩) x
theorem cop_par (z) (t : Tight W (ι := ι) z) (z') (t' : Tight W (ι := κ) z') (t₁ : Tight W (ι := ι.mul ν) fun j a => (W j).mv (ρ j a.2) (z j a.1))
    (e : ∀ᶠ j in (b.U : Filter ℕ), ∀ y, z' j (f j y) = (W j).mv (ρ j y.2) (z j y.1)) : cop S ν f ρ (S.par z) = S.par z' := by
  rw [cop, S.partition_copy _ _ t]
  exact S.par_op _ _ _ h.qi t₁ t' (e.mono fun j e y' y n => by rw [← e, show y' = f j y from by_contra fun u => n (if_neg u)])
end
theorem Fit.div (h : Fit a a') : ∀ᶠ j in (b.U : Filter ℕ), ∀ v, (a'.div a).s j v = a'.s j v / a.s j v ∧ a.s j v * (a'.div a).s j v ≤ a'.s j v :=
  eventually_all.2 fun v => ((h v).eventually_const_lt one_pos).mono fun j l => by
    have : (a'.div a).s j v = a'.s j v / a.s j v := max_eq_right (Nat.pos_of_ne_zero fun z => by simp [z] at l)
    exact ⟨this, this ▸ Nat.mul_div_le _ _⟩
theorem Fit.of_dvd (h : ∀ᶠ j in (b.U : Filter ℕ), ∀ v, a.s j v ∣ a'.s j v) : Fit a a' := fun v => tendsto_const_nhds.congr' (h.mono fun j h => by
  simp only [Nat.mul_div_cancel' (h v)]; exact (div_self (Nat.cast_pos.2 (a'.pos j v)).ne').symm)
theorem Times.dvd {p} (h : Times p a a') : ∀ᶠ j in (b.U : Filter ℕ), ∀ v, a.s j v ∣ a'.s j v := h.mono fun _ h v => h v ▸ dvd_mul_left _ _
theorem Times.fit' {p} (h : Times p a a') : Fit a a' := .of_dvd h.dvd
theorem Times.div {p} (h : Times p a a') : ∀ᶠ j in (b.U : Filter ℕ), ∀ v, (a'.div a).s j v = p j :=
  (h.and h.fit'.div).mono fun j h v => by rw [(h.2 v).1, h.1 v, Nat.mul_div_cancel _ (a.pos j v)]
theorem Fit.of_le {c : ℕ → Option V → ℕ} (l : ∀ v, ∀ᶠ j in (b.U : Filter ℕ), a.s j v * c j v ≤ a'.s j v)
    (h : ∀ v, Tendsto (fun j => ((a.s j v * c j v : ℕ) : ℝ) / a'.s j v) b.U (𝓝 1)) : Fit a a' := fun v =>
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (h v) tendsto_const_nhds ((l v).mono fun j l => by
      gcongr; exact (Nat.le_div_iff_mul_le (a.pos j v)).2 ((mul_comm _ _).trans_le l))
    (.of_forall fun j => div_le_one_of_le₀ (Nat.cast_le.2 (Nat.mul_div_le _ _)) (Nat.cast_nonneg _))
theorem Fit.trans (h : Fit a a') (h' : Fit a' a'') : Fit a a'' := .of_le (c := fun j v => a'.s j v / a.s j v * (a''.s j v / a'.s j v))
  (fun v => .of_forall fun j => by rw [← mul_assoc]; exact (Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)).trans (Nat.mul_div_le _ _)) fun v => by
    refine one_mul (1 : ℝ) ▸ ((h v).mul (h' v)).congr fun j => ?_
    have : (a'.s j v : ℝ) ≠ 0 := (Nat.cast_pos.2 (a'.pos j v)).ne'
    push_cast; field_simp
theorem Fit.sim (h : Fit a a') : (a.ix.mul (a'.div a).ix).Sim a'.ix := by
  have := (tendsto_finset_prod Finset.univ fun v _ => h v).const_sub 1
  rw [Finset.prod_const_one, sub_self] at this
  refine ExponentialSizeIndexSets.Sim.symm (this.congr' (h.div.mono fun j d => ?_))
  beta_reduce
  rw [sub_div, div_self (a'.ix.pos j).ne', Finset.prod_div_distrib]
  simp [fun v => (d v).1, Finset.prod_mul_distrib]
def Num (f : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ s r, ∀ e < s, ∀ q < r, f s r e q < s * r ∧ ∀ e' < s, ∀ q' < r, f s r e q = f s r e' q' → e = e' ∧ q = q'
theorem widen_eq₂ (x : S.X (amb ι a)) : wid S a ν x = S.op (swM k ι a.ix ν) (S.cp 1 x) := rfl
theorem widen_iso : Iso (wid S (ι := ι) a ν) := cop_iso S .sw _
end JetModuleSystems.S
