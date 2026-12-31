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
end JetModuleSystems.S
