import ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.UnramifiedQuadratic
import ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.ActionPolydisc
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.Loc.LocalModelAction
open C.Rec
open scoped C.Rec.Symb
variable {p : ℕ} [hp : Fact p.Prime] (𝔈 : Curve p) {ι κ ν Y : Type} [Fintype ι] [Fintype κ] [Fintype ν] {ρ : ℝ}

theorem rad_eq (x : 𝔈.X) : 𝔈.D.rad x = ‖𝔈.D.T x () 1‖ := pi_norm_const (ι := Unit) (𝔈.D.T x () 1)

theorem rad_p (x : 𝔈.X) : 𝔈.D.rad (p • x) = 𝔈.D.rad x ^ p ^ 2 := by rw [rad_eq, rad_eq, 𝔈.T_p, norm_pow]

theorem rad_zero : 𝔈.D.rad 0 = 0 := by
  have := rad_p 𝔈 0
  rw [smul_zero] at this
  by_contra h
  exact (pow_lt_self_of_lt_one₀ (lt_of_le_of_ne' (norm_nonneg _) h) (𝔈.D.rad_lt 0) (Nat.one_lt_pow two_ne_zero hp.out.one_lt)).ne' this

theorem T_zero {b : PInvertedNaturals p} (h : b ≠ 0) : 𝔈.D.T 0 () b = 0 := by
  rw [← norm_eq_zero, norm_addChar, ← rad_eq, rad_zero, Real.zero_rpow (by simpa)]

def discMorphisms (D : Disc p κ Y) {R : Subring ℂ_[p]} (hR : W2 p ≤ R) : Submodule (Q2 p) (Y → 𝔈.X) where
  carrier := {φ | D.IsMor 𝔈.D R φ}
  zero_mem' _ b := Disc.const_mem (c := 𝔈.D.T 0 () b) <| by by_cases h : b = 0 <;> simp [h, T_zero]
  add_mem' h k := (𝔈.add_mor.mono hR).comp (Disc.IsMor.prod h k)
  smul_mem' c _ h := ((𝔈.smul_mor c).mono hR).comp h

theorem lin_mul (A : Matrix ι κ (Q2 p)) (B : Matrix κ ν (Q2 p)) (x) : 𝔈.lin (A * B) x = 𝔈.lin A (𝔈.lin B x) := by
  ext i
  simp only [Curve.lin, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem lin_pt (A : Matrix ι κ (Q2 p)) (s k) : 𝔈.lin A (𝔈.pt s k) = 𝔈.pt s (A.mulVec k) := by
  ext i
  simp only [Curve.lin, Curve.pt, Matrix.mulVec, dotProduct, Finset.sum_smul, mul_smul]

theorem isMor_lin (A : Matrix ι κ (Q2 p)) : (𝔈.disc κ).IsMor (𝔈.disc ι) (W2 p) (𝔈.lin A) := fun i => by
  have : ∑ j, A i j • (fun x : κ → 𝔈.X => x j) ∈ discMorphisms 𝔈 (𝔈.disc κ) le_rfl :=
    sum_mem fun j _ => Submodule.smul_mem _ _ fun _ a => Disc.T_mem (D := 𝔈.disc κ) j a
  rw [Finset.sum_fn] at this
  exact this ()

theorem ppow_add (m n : ℤ) : ppow p (m + n) = ppow p m * ppow p n :=
  Subtype.ext (zpow_add₀ (Nat.cast_ne_zero.2 hp.out.ne_zero) m n)
theorem ppow_zero : ppow p 0 = 1 := Subtype.ext (zpow_zero _)

theorem T_zpow (n : ℤ) (x : 𝔈.X) (b : PInvertedNaturals p) : 𝔈.D.T ((p : Q2 p) ^ n • x) () b = 𝔈.D.T x () (ppow p (2 * n) * b) := by
  have e (n : ℤ) (b) : 𝔈.D.T ((p : Q2 p) ^ (n + 1) • x) () b = 𝔈.D.T ((p : Q2 p) ^ n • x) () (ppow p 2 * b) := by
    rw [zpow_add_one₀ (Nat.cast_ne_zero.2 hp.out.ne_zero), mul_comm, mul_smul, Nat.cast_smul_eq_nsmul, 𝔈.T_p,
      ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_pow]
    rfl
  induction n using Int.induction_on generalizing b with
  | zero => simp [ppow_zero]
  | succ n ih => rw [e, ih, ← mul_assoc, ← ppow_add, mul_add_one]
  | pred n ih =>
    have := e (-n - 1) (ppow p (-2) * b)
    rw [sub_add_cancel, ih, ← mul_assoc, ← mul_assoc, ← ppow_add, ← ppow_add, add_neg_cancel, ppow_zero, one_mul] at this
    rw [← this, mul_sub_one, sub_eq_add_neg]

variable [DecidableEq ι] [DecidableEq κ] {A B : Matrix ι ι (Q2 p)}

theorem lin_diagonal (d : ι → Q2 p) (x i) : 𝔈.lin (.diagonal d) x i = d i • x i := by simp [Curve.lin, Matrix.diagonal_apply]

theorem lin_one : 𝔈.lin (1 : Matrix ι ι (Q2 p)) = id := funext₂ fun x i => (lin_diagonal 𝔈 _ x i).trans (one_smul _ _)

theorem isAdic_lin (hA : IsUnit A) : (𝔈.disc ι).IsAdic (𝔈.disc ι) (𝔈.lin A) := by
  obtain ⟨B, h⟩ := hA.exists_left_inv
  exact (isMor_lin 𝔈 A).isAdic (isMor_lin 𝔈 B) fun x => by rw [← lin_mul, h, lin_one, id]

theorem pull_one : 𝔈.pull (1 : Matrix ι ι (Q2 p)) = 1 := by rw [Curve.pull, lin_one, Disc.pull_id]

theorem pull_mul (hA : IsUnit A) (hB : IsUnit B) : 𝔈.pull (A * B) = 𝔈.pull B * 𝔈.pull A := by
  rw [Curve.pull, funext (lin_mul 𝔈 A B)]
  exact (isAdic_lin 𝔈 hA).pull_comp (isAdic_lin 𝔈 hB)

theorem norm_pull (hA : IsUnit A) (α : M p ι) : ‖𝔈.pull A α‖ = ‖α‖ := by
  refine ((isAdic_lin 𝔈 hA).norm_pull_le α).antisymm ?_
  obtain ⟨u, rfl⟩ := hA
  have : ‖(𝔈.pull (u⁻¹).1 * 𝔈.pull u.1) α‖ ≤ ‖𝔈.pull u.1 α‖ := (isAdic_lin 𝔈 u⁻¹.isUnit).norm_pull_le _
  rwa [← pull_mul 𝔈 u.isUnit u⁻¹.isUnit, u.mul_inv, pull_one] at this

theorem pull_single (hA : IsUnit A) (a : Pole p ι) :
    𝔈.pull A (.single a) = (𝔈.disc ι).inv fun i x => 𝔈.D.T (𝔈.lin A x i) () (a.e i) := Symb.pull_single (isAdic_lin 𝔈 hA) a

theorem isSys_lin (hA : IsUnit A) (a : ι → PInvertedNaturals p) : (𝔈.disc ι).IsSys fun i x => 𝔈.D.T (𝔈.lin A x i) () (a i) :=
  Symb.adic_pows (isAdic_lin 𝔈 hA) a

theorem isUnit_diagonal {d : ι → Q2 p} (h : ∀ i, d i ≠ 0) : IsUnit (Matrix.diagonal d) :=
  Matrix.isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => (h i).isUnit)

theorem isUnit_zpow (n : ℤ) : IsUnit (Matrix.diagonal fun _ : ι => (p : Q2 p) ^ n) :=
  isUnit_diagonal fun _ => zpow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)

theorem pull_zpow (n : ℤ) (a : Pole p ι) : 𝔈.pull (.diagonal fun _ => (p : Q2 p) ^ n) (.single a) = .single (scalePole (2 * n) a) := by
  simp only [pull_single 𝔈 (isUnit_zpow n), lin_diagonal, T_zpow]
  exact Disc.inv_pows (D := 𝔈.disc ι) (scalePole (2 * n) a)

theorem pull_fromBlocks {B : Matrix κ κ (Q2 p)} (hA : IsUnit A) (hB : IsUnit B) (α : M p ι) (β : M p κ) :
    𝔈.pull (.fromBlocks A 0 0 B) (α.tmul β) = (𝔈.pull A α).tmul (𝔈.pull B β) := by
  set L := 𝔈.pull (.fromBlocks A 0 0 B)
  refine Symb.clm_ext (L ∘L Symb.tmulRightFactor β) (Symb.tmulRightFactor (𝔈.pull B β) ∘L 𝔈.pull A) (fun a => ?_) α
  refine Symb.clm_ext (L ∘L Symb.tmulLeftFactor (.single a)) (Symb.tmulLeftFactor (𝔈.pull A (.single a)) ∘L 𝔈.pull B) (fun b => ?_) β
  simp only [ContinuousLinearMap.comp_apply, Symb.tmulLeftFactor_apply, L]
  rw [Symb.single_tmul, pull_single 𝔈 (Matrix.isUnit_fromBlocks_zero₂₁.2 ⟨hA, hB⟩), pull_single 𝔈 hA, pull_single 𝔈 hB,
    ← (isSys_lin 𝔈 hA _).inv_prod (isSys_lin 𝔈 hB _)]
  refine .trans ?_ (renameVariables_inv (D := 𝔈.disc (ι ⊕ κ)) (e := .refl _) (φ := fun x => (x ∘ .inl, x ∘ .inr))
    (by rintro x (i | i) <;> rfl) ((isSys_lin 𝔈 hA a.e).prod (isSys_lin 𝔈 hB b.e))).symm
  congr 1
  ext (i | i) x <;> simp [Curve.lin] <;> rfl

variable (p) in
def toC : Z2 p →+* ℂ_[p] := (algebraMap (PadicAlgCl p) ℂ_[p]).comp (Z2 p).subtype

theorem norm_toC (c : Z2 p) : ‖toC p c‖ = ‖c‖ := PadicComplex.norm_extends p c.1
theorem isEmbedding_toC : IsEmbedding (toC p) := (AddMonoidHomClass.isometry_of_norm _ norm_toC).isEmbedding

theorem toC_mat (hA : IsUnit A) (a b : Pole p ι) : toC p (𝔈.mat A a b) = 𝔈.pull A (.single a) b := by
  obtain ⟨c, h, e⟩ := (isAdic_lin 𝔈 hA).isOver (isMor_lin 𝔈 A) a b
  exact Function.invFun_eq (f := fun c : Z2 p => ((c : PadicAlgCl p) : ℂ_[p])) ⟨⟨c, h⟩, e⟩

theorem null_mat (hA : IsUnit A) (a : Pole p ι) : Null (𝔈.mat A a) := isEmbedding_toC.tendsto_nhds_iff.2 <| by
  simpa only [Function.comp_def, toC_mat 𝔈 hA, map_zero] using M.tendsto _

theorem hasSum_pull (hA : IsUnit A) (α : M p ι) (b : Pole p ι) : HasSum (fun a => toC p (𝔈.mat A a b) * α a) (𝔈.pull A α b) := by
  simpa [toC_mat 𝔈 hA, mul_comm] using (Symb.ev b ∘L 𝔈.pull A).hasSum α.hasSum_single

theorem op_eq_pull (hA : IsUnit A) (α : M p ι) : 𝔈.op A α = 𝔈.pull A α := funext fun b =>
  (tsum_congr fun a => Algebra.smul_def (𝔈.mat A a b).1 (α a)).trans (hasSum_pull 𝔈 hA α b).tsum_eq

theorem hasSum_mat (hA : IsUnit A) (hB : IsUnit B) (a c : Pole p ι) : HasSum (fun b => 𝔈.mat B b c * 𝔈.mat A a b) (𝔈.mat (A * B) a c) := by
  rw [← isEmbedding_toC.isInducing.hasSum_iff, toC_mat 𝔈 (hA.mul hB), pull_mul 𝔈 hA hB]
  simp only [Function.comp_def, map_mul, toC_mat 𝔈 hA]
  exact hasSum_pull 𝔈 hB _ c

theorem mat_submatrix (hA : IsUnit A) (e : κ ≃ ι) (a b : Pole p ι) :
    𝔈.mat (A.submatrix e e) (subPole e a) (subPole e b) = 𝔈.mat A a b := by
  have h := (Matrix.isUnit_submatrix_equiv e e).2 hA
  refine isEmbedding_toC.injective ?_
  rw [toC_mat 𝔈 h, toC_mat 𝔈 hA, pull_single 𝔈 h, pull_single 𝔈 hA, ← rename_apply₂,
    renameVariables_inv (D := 𝔈.disc ι) (φ := (· ∘ e)) (fun _ _ => rfl) (isSys_lin 𝔈 h _)]
  congr 2; ext i x
  simp [Curve.lin, subPole, ← e.sum_comp]

theorem mat_fromBlocks {B : Matrix κ κ (Q2 p)} (hA : IsUnit A) (hB : IsUnit B) (a b : Pole p (ι ⊕ κ)) :
    𝔈.mat (.fromBlocks A 0 0 B) a b = 𝔈.mat A (subPole .inl a) (subPole .inl b) * 𝔈.mat B (subPole .inr a) (subPole .inr b) := by
  refine isEmbedding_toC.injective ?_
  obtain ⟨⟨a, a'⟩, rfl⟩ := Symb.poleEquiv.symm.surjective a
  rw [map_mul, toC_mat 𝔈 hA, toC_mat 𝔈 hB, toC_mat 𝔈 (Matrix.isUnit_fromBlocks_zero₂₁.2 ⟨hA, hB⟩), ← Symb.single_tmul,
    pull_fromBlocks 𝔈 hA hB, M.tmul_apply]
  rfl

theorem isUnit_blockDiagonal {I : κ → Type} [∀ w, Fintype (I w)] [∀ w, DecidableEq (I w)] {A : ∀ w, Matrix (I w) (I w) (Q2 p)}
    (hA : ∀ w, IsUnit (A w)) : IsUnit (Matrix.blockDiagonal' A) := (Pi.isUnit_iff.2 hA).map (Matrix.blockDiagonal'RingHom I (Q2 p))

theorem mat_blockDiagonal : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] {I : κ → Type} [∀ w, Fintype (I w)] [∀ w, DecidableEq (I w)]
    {A : ∀ w, Matrix (I w) (I w) (Q2 p)}, (∀ w, IsUnit (A w)) → ∀ a b : Pole p (Σ w, I w),
    𝔈.mat (Matrix.blockDiagonal' A) a b = ∏ w, 𝔈.mat (A w) (subPole (Sigma.mk w) a) (subPole (Sigma.mk w) b) := by
  refine @Fintype.induction_empty_option _ ?_ ?_ ?_
  · intro κ ν _ e ih _ I _ _ A hA a b
    letI := Fintype.ofEquiv ν e.symm
    letI := Classical.decEq κ
    let f := Equiv.sigmaCongrLeft (β := I) e
    have : (Matrix.blockDiagonal' A).submatrix f f = .blockDiagonal' fun w => A (e w) := by
      refine Matrix.ext fun ⟨w, i⟩ ⟨w', j⟩ => ?_
      obtain rfl | h := eq_or_ne w w'
      · exact (Matrix.blockDiagonal'_apply_eq A _ i j).trans (by simp)
      · exact (Matrix.blockDiagonal'_apply_ne A i j (e.injective.ne h)).trans (by simp [Matrix.blockDiagonal'_apply, h])
    rw [← mat_submatrix 𝔈 (isUnit_blockDiagonal hA) f, this, ih fun w => hA _, ← e.prod_comp]
    rfl
  · intro _ I _ _ A _ a b
    refine isEmbedding_toC.injective ?_
    rw [Subsingleton.elim (Matrix.blockDiagonal' A) 1, toC_mat 𝔈 isUnit_one, pull_one, show b = a from Pole.ext (Subsingleton.elim _ _)]
    simp [M.single_apply]
  · intro κ _ ih _ I _ _ A hA a b
    letI := Classical.decEq κ
    let f : I none ⊕ (Σ w, I (some w)) ≃ Σ w, I w := ⟨Sum.elim (Sigma.mk none) fun x => ⟨some x.1, x.2⟩,
      fun | ⟨none, i⟩ => .inl i | ⟨some w, i⟩ => .inr ⟨w, i⟩, by rintro (i | i) <;> rfl, by rintro ⟨_ | w, i⟩ <;> rfl⟩
    have : (Matrix.blockDiagonal' A).submatrix f f = .fromBlocks (A none) 0 0 (.blockDiagonal' fun w => A (some w)) := by
      refine Matrix.ext ?_
      rintro (i | ⟨w, i⟩) (j | ⟨w', j⟩) <;> simp [f, Matrix.blockDiagonal'_apply']
    rw [← mat_submatrix 𝔈 (isUnit_blockDiagonal hA) f, this, mat_fromBlocks 𝔈 (hA _) (isUnit_blockDiagonal fun w => hA _),
      ih fun w => hA _, Fintype.prod_option]
    rfl

theorem mat_diagonal {d : ι → Q2 p} (hd : ∀ i, d i ≠ 0) (a b : Pole p ι) : 𝔈.mat (.diagonal d) a b =
    ∏ i, 𝔈.mat (.diagonal fun _ : Unit => d i) (subPole (fun _ => i) a) (subPole (fun _ => i) b) := by
  let e : (Σ _ : ι, Unit) ≃ ι := Equiv.sigmaPUnit ι
  have := mat_blockDiagonal 𝔈 ι (fun i => isUnit_diagonal fun _ : Unit => hd i) (subPole e a) (subPole e b)
  rw [Matrix.blockDiagonal'_diagonal] at this
  rw [← mat_submatrix 𝔈 (isUnit_diagonal hd) e, Matrix.submatrix_diagonal_equiv]
  exact this

end ArtinSoluble.L.Loc.LocalModelAction
