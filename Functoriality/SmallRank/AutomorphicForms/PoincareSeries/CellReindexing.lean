import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.CellStatement
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.SymplecticBasic
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}

theorem UpperUni.det {ν : Matrix (Fin n) (Fin n) F} (h : UpperUni ν) : ν.det = 1 := by
  rw [det_of_upperTriangular (fun i j hij => h.2 i j hij)]; simp [h.1]
theorem upperUni_one : UpperUni (1 : Matrix (Fin n) (Fin n) F) :=
  ⟨fun i => by simp, fun i j h => one_apply_ne h.ne'⟩
theorem superdiagSum_one₄ : superdiagSum (1 : Matrix (Fin n) (Fin n) F) = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h
  · exact one_apply_ne (by rintro rfl; omega)
  · rfl
theorem UpperUni.mul {ν μ : Matrix (Fin n) (Fin n) F} (h : UpperUni ν) (h' : UpperUni μ) :
    UpperUni (ν * μ) := by
  refine ⟨fun i => ?_, fun i j hij => BlockTriangular.mul (b := id) (fun i j => h.2 i j)
    (fun i j => h'.2 i j) hij⟩
  rw [mul_apply, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp), h.1, h'.1, mul_one]
  rcases lt_or_gt_of_ne hj with l | l
  · rw [h.2 i j l, zero_mul]
  · rw [h'.2 j i l, mul_zero]
def unitriangularGL {ν : Matrix (Fin n) (Fin n) F} (h : UpperUni ν) : GL (Fin n) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero ν (by rw [h.det]; exact one_ne_zero)
theorem UpperUni.inv {ν : GL (Fin n) F} (h : UpperUni ν.val) : UpperUni (ν⁻¹).val := by
  have hi : Invertible ν.val := ν.invertible
  have ht : ∀ i j, j < i → (ν⁻¹).val i j = 0 := by
    have := blockTriangular_inv_of_blockTriangular (M := ν.val) (b := id) (fun i j => h.2 i j)
    rw [Matrix.coe_units_inv]; exact fun i j hij => this hij
  refine ⟨fun i => ?_, ht⟩
  have e : ((ν⁻¹).val * ν.val) i i = 1 := by simp
  rw [mul_apply, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp), h.1, mul_one] at e
  · exact e
  rcases lt_or_gt_of_ne hj with l | l
  · rw [ht i j l, zero_mul]
  · rw [h.2 j i l, mul_zero]
section reps
variable {Rep : (Fin n → F) → Set (GL (Fin n) F)}
theorem IsReps.ex (hR : IsReps Rep) {y : Fin n → F} (a : GL (Fin n) F) (ha : lastBasisVector n F ᵥ* a.val = y) :
    ∃ a' : Rep y, ∃ ν : GL (Fin n) F, UpperUni ν.val ∧ a = ν * a'.1 := by
  obtain ⟨a', ⟨h1, ν, hν, e⟩, -⟩ := (hR y).2 a ha
  exact ⟨⟨a', h1⟩, unitriangularGL hν, hν, Units.ext e⟩
theorem IsReps.uniq (hR : IsReps Rep) {y : Fin n → F} (a a' : Rep y) (ν : GL (Fin n) F)
    (hν : UpperUni ν.val) (e : a.1 = ν * a'.1) : a = a' := by
  obtain ⟨b, -, hb⟩ := (hR y).2 a ((hR y).1 a a.2)
  exact Subtype.ext ((hb a ⟨a.2, 1, upperUni_one, by simp⟩).trans
    (hb a' ⟨a'.2, ν.val, hν, by rw [e]; rfl⟩).symm)
end reps

variable {ψ : Psi F S0} {wre : InfinitePlace F → Mat n ℝ → ℂ} {wS : (v : S0) → Mat n (Fv F v) → ℂ}
def rationalSymplecticAction (h : Mat n F) (hh : h ∈ Sp n F) (x : SAdicSymplecticGroup F S0 n) : SAdicSymplecticGroup F S0 n :=
  (fun w => ⟨h.map (re w) * (x.1 w).val, mul_mem (SymplecticGroup.map_mem hh _) (x.1 w).2⟩,
   fun v => ⟨h.map (toV v.1) * (x.2 v).val, mul_mem (SymplecticGroup.map_mem hh _) (x.2 v).2⟩)
theorem wR_mul_eq_wR_actR (k h : Mat n F) (hh : h ∈ Sp n F) (x : SAdicSymplecticGroup F S0 n) :
    wR wre wS (k * h) x = wR wre wS k (rationalSymplecticAction h hh x) := by
  simp only [wR, rationalSymplecticAction, Matrix.map_mul, Matrix.mul_assoc]
theorem IsWhittakerEquivariant.left (hw : IsWhittakerEquivariant ψ wre wS) (ν : GL (Fin n) F) {b : Matrix (Fin n) (Fin n) F}
    (hν : UpperUni ν.val) (hb : b.IsSymm) {h : Mat n F} (hh : h ∈ Sp n F) (x : SAdicSymplecticGroup F S0 n) :
    wR wre wS (siegelLeviBlockMatrix ν * siegelUnipotentMatrix b * h) x = ψ.R (superdiagSum ν.val + qf b (lastBasisVector n F)) * wR wre wS h x := by
  rw [wR_mul_eq_wR_actR _ _ hh, hw ν b _ hν hb, ← wR_mul_eq_wR_actR _ _ hh, Matrix.one_mul]
theorem IsWhittakerEquivariant.mid (hw : IsWhittakerEquivariant ψ wre wS) (a : GL (Fin n) F) {b : Matrix (Fin n) (Fin n) F}
    (hb : b.IsSymm) {h : Mat n F} (hh : h ∈ Sp n F) (x : SAdicSymplecticGroup F S0 n) :
    wR wre wS (siegelLeviBlockMatrix a * siegelUnipotentMatrix b * h) x = ψ.R (qf b (lastBasisVector n F ᵥ* a.val)) * wR wre wS (siegelLeviBlockMatrix a * h) x := by
  have e : siegelLeviBlockMatrix a * siegelUnipotentMatrix b = siegelLeviBlockMatrix 1 * siegelUnipotentMatrix (a.val * b * a.valᵀ) * siegelLeviBlockMatrix a := by
    rw [siegelLeviMatrix_one, Matrix.one_mul, nM_mul_mM_eq_mM_mul_nM]
    simp [Matrix.mul_assoc, ← transpose_mul]
  rw [e, Matrix.mul_assoc, hw.left 1 upperUni_one
    (by simp [IsSymm, transpose_mul, hb.eq, Matrix.mul_assoc]) (mul_mem (mM_mem_symplectic a) hh)]
  congr 2
  rw [Units.val_one, superdiagSum_one₄, zero_add, qf, qf, ← vecMul_vecMul, ← vecMul_vecMul,
    vecMul_transpose, dotProduct_comm, dotProduct_mulVec, dotProduct_comm]

end AdelicSymplecticBasics
end
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable {ψ : Psi F S0} {wre : InfinitePlace F → Mat n ℝ → ℂ} {wS : (v : S0) → Mat n (Fv F v) → ℂ}
  {Rep : (Fin n → F) → Set (GL (Fin n) F)} {C : Cover F n} {sg : ℤ} {ς : ℝ}

theorem IsPrimeToPlaces.ne {T : ℕ} (h : IsPrimeToPlaces S0 T) : (T : F) ≠ 0 := by
  have : T ≠ 0 := by rintro rfl; exact h.1 (by simp)
  exact_mod_cast this
theorem Cover.coverProjection_map_mul (x y : C.G) : C.pr (x * y) = C.pr x * C.pr y := C.projMapMul x y
theorem Cover.isUnit_det_proj (x : C.G) : IsUnit (C.pr x).det := SymplecticGroup.symplectic_det (C.proj_mem₂ x)
theorem Cover.cover_proj_one : C.pr 1 = 1 := by
  have h := C.coverProjection_map_mul 1 1
  rw [mul_one] at h
  have := congrArg (· * (C.pr 1)⁻¹) h
  simpa [mul_nonsing_inv_cancel_right _ _ (C.isUnit_det_proj 1), mul_nonsing_inv _ (C.isUnit_det_proj 1)] using this.symm
theorem Cover.ker {x x' : C.G} (h : C.pr x = C.pr x') : C.pr (x * x'⁻¹) = 1 := by
  rw [C.coverProjection_map_mul, h, ← C.coverProjection_map_mul, mul_inv_cancel, C.cover_proj_one]
theorem Sec.W_left (σ : Sec ψ C sg ς) (x : C.G) (τ : ℝ) (ν a : GL (Fin n) F) (hν : UpperUni ν.val) :
    σ.W x τ (ν * a) = ψ.f (superdiagSum ν.val) * σ.W x τ a := by
  rw [Sec.W, map_mul, Module.End.mul_apply, σ.whittakerEquivariant ν _ hν]; rfl
theorem rows_eq (g : Mat n F) : g.toRows₂ = fromCols g.toBlocks₂₁ g.toBlocks₂₂ := by
  ext i (j | j) <;> rfl
end AdelicSymplecticBasics
end
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable {ψ : Psi F S0} {wre : InfinitePlace F → Mat n ℝ → ℂ} {wS : (v : S0) → Mat n (Fv F v) → ℂ}
  {Rep : (Fin n → F) → Set (GL (Fin n) F)} {C : Cover F n} {sg : ℤ} {ς : ℝ} {γ0 : ℂ}

def Rel (a : GL (Fin n) F) (h k : Mat n F) : Prop := h.toRows₂ = (a⁻¹).valᵀ * k.toRows₂
theorem Rel.trans {a a' : GL (Fin n) F} {h k l : Mat n F} (h1 : Rel a h k) (h2 : Rel a' k l) :
    Rel (a * a') h l := by
  unfold Rel at *
  rw [h1, h2, _root_.mul_inv_rev, Units.val_mul, transpose_mul, Matrix.mul_assoc]
theorem Rel.symm {a : GL (Fin n) F} {h k : Mat n F} (h1 : Rel a h k) : Rel a⁻¹ k h := by
  unfold Rel at *
  rw [h1, ← Matrix.mul_assoc, ← transpose_mul]; simp
theorem Rel.eq_one {a : GL (Fin n) F} {k : Mat n F} (hk : k ∈ Sp n F) (h : Rel a k k) : a = 1 := by
  have hu := SymplecticGroup.symplectic_det hk
  unfold Rel at h
  have e := congrArg (fun M : Matrix (Fin n) (Fin n ⊕ Fin n) F => M * k⁻¹) h
  simp only [Matrix.mul_assoc, ← toRows₂_mul', mul_nonsing_inv _ hu] at e
  rw [rows_eq, mul_fromCols, fromCols_ext_iff, ← fromBlocks_one, toBlocks_fromBlocks₂₂] at e
  have e2 : (a⁻¹).valᵀ = 1 := by simpa using e.2.symm
  have e3 : (a⁻¹).val = 1 := by simpa using congrArg transpose e2
  exact inv_eq_one.1 (Units.ext e3)
end AdelicSymplecticBasics
end
end
