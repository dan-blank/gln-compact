import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.AnnulusSheaf
import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Corestriction
open Filter Topology Function
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk.Pull
variable {p : ℕ} [Fact p.Prime] {K K' : PField p} {R n m k : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype k] [DecidableEq k] {s : Weil p} [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] {ρ : ContinuousWeilRep K R n} {ρ' : ContinuousWeilRep K' R n}

variable (p) in
def mv (X : Matrix m n R) : (n → Per p R) →+ m → Per p R := .mk' (X.map (algebraMap R _)).mulVec (Matrix.mulVec_add _)

theorem mv_apply (X : Matrix m n R) (x) : mv p X x = X.map (algebraMap R _) *ᵥ x := rfl
theorem mv_mv (X : Matrix m n R) (Y : Matrix n k R) (x) : mv p X (mv p Y x) = mv p (X * Y) x := by simp [mv_apply]
theorem mv_one (x) : mv p (1 : Matrix n n R) x = x := by simp [mv_apply]
theorem mv_cont (X : Matrix m n R) : Continuous (mv p X) := continuous_const.matrix_mulVec continuous_id
theorem mv_smul (X : Matrix m n R) (x) : mv p X (s • x) = s • mv p X x := by
  ext; simp [mv_apply, Matrix.mulVec, dotProduct, Finset.smul_sum]
theorem tw_eq (w x) : tw ρ w x = mv p (ρ w) (w.1 • x) := rfl

variable (ρ) in
def rep : Representation R (weil K) (n → Per p R) where
  toFun w := tw ρ w
  map_one' := LinearMap.ext fun x => by simp [tw_eq, mv_one]
  map_mul' v w := LinearMap.ext fun x => by simp [tw_eq, mv_smul, mv_mv, mul_smul]

theorem cls_sum {ι : Type} [Fintype ι] {c : ι → _} (h : ∀ i, c i ∈ Z1 ρ) : cls ρ (∑ i, c i) = ∑ i, cls ρ (c i) := by
  simp only [cls_eq (sum_mem fun i _ => h i), cls_eq (h _), ← map_sum]
  exact congrArg _ (Subtype.ext (by simp))

theorem exact {ρ₁ : ContinuousWeilRep K R m} {ρ₂ : ContinuousWeilRep K R k} {X : Matrix n m R} {Y : Matrix k n R}
    (a : IsPeriod (X.map (algebraMap R _)) ρ₁ ρ) (b : IsPeriod (Y.map (algebraMap R _)) ρ ρ₂) (i : Injective X.mulVec)
    (e : Exact X.mulVec Y.mulVec) (s : Surjective Y.mulVec) : Exact a.mul b.mul := by
  obtain ⟨S, hS⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.1 s
  have YX : Y * X = 0 := Matrix.ext_iff_mulVec.2 fun v => by simpa using e.apply_apply_eq_zero v
  obtain ⟨T, hT⟩ : ∃ T : Matrix m n R, X * T = 1 - S * Y := by
    have : Y * (1 - S * Y) = 0 := by simp [Matrix.mul_sub, ← Matrix.mul_assoc, hS]
    choose t h using fun j => (e fun i => (1 - S * Y : Matrix n n R) i j).1 (funext fun i => congrFun₂ this i j)
    exact ⟨.of fun i j => t j i, Matrix.ext fun i j => congrFun (h j) i⟩
  have TX : T * X = 1 := Matrix.ext_iff_mulVec.2 fun v => i (by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hT]; simp [Matrix.sub_mul, Matrix.mul_assoc, YX])
  have inj : Injective (mv p X) := LeftInverse.injective (g := mv p T) fun x => by rw [mv_mv, TX, mv_one]
  have eX : ∀ w x, mv p X (tw ρ₁ w x) = tw ρ w (mv p X x) := a.mor.comm
  have eY : ∀ w x, mv p Y (tw ρ w x) = tw ρ₂ w (mv p Y x) := b.mor.comm
  refine fun y => ⟨fun h => ?_, ?_⟩; swap
  · rintro ⟨x, rfl⟩
    obtain ⟨c, z, rfl⟩ := x.exists_cls
    rw [a.mul_cls z, b.mul_cls (a.mem z), ← cls_zero]
    exact congrArg _ (funext fun w => (mv_mv Y X _).trans (by simp [YX, mv_apply]))
  obtain ⟨c, z, rfl, h0⟩ : ∃ c ∈ Z1 ρ, cls ρ c = y ∧ ∀ w, mv p Y (c w) = 0 := by
    obtain ⟨c, z, rfl⟩ := y.exists_cls
    obtain ⟨x, h⟩ := (cls_eq_zero (b.mem z)).1 ((b.mul_cls z).symm.trans h)
    have z' := sub_mem z (cob_mem ρ (mv p S x))
    refine ⟨_, z', ((cls_eq_iff z z').2 ⟨_, (sub_sub_cancel _ _).symm⟩).symm, fun w => ?_⟩
    simp only [Pi.sub_apply, cob_apply, map_sub, eY, mv_mv, hS, mv_one]
    exact sub_eq_zero.2 (congrFun h w).symm
  have k : ∀ w, mv p X (mv p T (c w)) = c w := fun w => by
    rw [mv_mv, hT, mv_apply, Matrix.map_sub _ (map_sub _), Matrix.sub_mulVec, ← mv_apply, ← mv_apply, ← mv_mv, h0, map_zero, sub_zero, mv_one]
  have z' : (fun w => mv p T (c w)) ∈ Z1 ρ₁ := ⟨(mv_cont T).comp z.1, fun v w => inj (by simp only [map_add, eX, k]; exact z.2 v w)⟩
  exact ⟨_, (a.mul_cls z').trans (congrArg _ (funext k))⟩

def hom (h : Conj s ρ ρ') : weil K' →* weil K := h.mor.φ

@[simp] theorem hom_val (h : Conj s ρ ρ') (w) : (hom h w).1 = s⁻¹ * w * s := rfl

theorem mem_hom (h : Conj s ρ ρ') {w} : w ∈ (hom h).range ↔ s * w.1 * s⁻¹ ∈ weil K' :=
  ⟨by rintro ⟨w, rfl⟩; simp [mul_assoc], fun m => ⟨⟨_, m⟩, by ext; simp [mul_assoc]⟩⟩

theorem smul_rep (h : Conj s ρ ρ') (w x) : s • rep ρ (hom h w) x = tw ρ' w (s • x) := h.mor.comm w x

variable [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] K']

variable (K) in
theorem index_weil : (weil K).index = Module.finrank ℚ_[p] K := by
  rw [← AlgHom.card ℚ_[p] K (PadicAlgCl p), ← Nat.card_eq_fintype_card]
  refine Nat.card_eq_of_bijective (fun q => (gal q.out).toAlgHom.comp K.val) ⟨fun a b e => ?_, fun σ => ?_⟩
  · rw [← a.out_eq', ← b.out_eq', QuotientGroup.eq, WeilDegreesDigits.inv_mul_mem]; exact DFunLike.congr_fun e.symm
  · obtain ⟨w, h⟩ := exists_weil_emb σ
    exact ⟨w, AlgHom.ext fun x => (WeilDegreesDigits.inv_mul_mem.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' (w : _ ⧸ weil K))) x).symm.trans (h x)⟩

theorem index_hom (h : Conj s ρ ρ') : (hom h).range.index * Module.finrank ℚ_[p] K = Module.finrank ℚ_[p] K' := by
  rw [← index_weil, ← index_weil, ← (weil K').index_comap_of_surjective (f := (MulAut.conj s).toMonoidHom) (MulAut.conj s).surjective,
    show (hom h).range = ((weil K').comap (MulAut.conj s).toMonoidHom).subgroupOf _ from Subgroup.ext fun _ => mem_hom h]
  exact Subgroup.relIndex_mul_index fun w m => by simpa [mul_assoc] using h.conj_mem ⟨s * w * s⁻¹, m⟩

instance (h : Conj s ρ ρ') : Fintype (weil K ⧸ (hom h).range) :=
  Subgroup.fintypeOfIndexNeZero (left_ne_zero_of_mul ((index_hom h).trans_ne Module.finrank_pos.ne'))

theorem index_smul (h : Conj s ρ ρ') {x} (e : h.pull x = 0) : (Fintype.card (weil K ⧸ (hom h).range) : R) • x = 0 := by
  obtain ⟨c, z, rfl⟩ := x.exists_cls
  obtain ⟨m, e⟩ := (cls_eq_zero (h.mem z)).1 ((h.pull_cls z).symm.trans e)
  obtain ⟨y, k⟩ := Corestriction₃.trace_cob (rep ρ) (hom h) (.id _) (fun _ _ => rfl) z.2 (s⁻¹ • m) fun u => smul_left_cancel s (by
    rw [smul_sub, smul_rep, smul_inv_smul]; exact (congrFun e u).symm)
  rw [← cls_smul _ z, cls_eq_zero (Submodule.smul_mem _ _ z)]
  exact ⟨y, funext fun w => (k w).trans (by simp [Nat.cast_smul_eq_nsmul])⟩

variable {δ : Kˣ →ₜ* Rˣ} {δ' : K'ˣ →ₜ* Rˣ}

variable (un : ∀ n : ℕ, n ≠ 0 → IsUnit (n : R))
include un

theorem injective (h : Conj s ρ ρ') : Injective h.pull :=
  (injective_iff_map_eq_zero _).2 fun _ e => (un _ Fintype.card_ne_zero).smul_eq_zero.1 (index_smul h e)

end ArtinSoluble.L.Blk.Pull
