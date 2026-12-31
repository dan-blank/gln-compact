import ArtinConjecture.GaloisFields.Statements.BaseChange.WeilRepresentations
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_l1c
open ArtinGalois.Par ArtinGalois.EL
open LocalCorrespondence (WD)
open scoped Matrix

section loc
variable {x : LocalCorrespondence.LF}

theorem q_ne_zero_nat (x : LocalCorrespondence.LF) : x.q ≠ 0 := by
  unfold LocalCorrespondence.LF.q; rw [Ne, Ideal.absNorm_eq_zero_iff]; exact x.v.ne_bot

theorem q_ne_zero (x : LocalCorrespondence.LF) : (x.q : ℂ) ≠ 0 := by exact_mod_cast q_ne_zero_nat x

theorem one_lt_q (x : LocalCorrespondence.LF) : 1 < x.q := by
  have h0 := q_ne_zero_nat x
  have h1 : x.q ≠ 1 := by
    unfold LocalCorrespondence.LF.q; rw [Ne, Ideal.absNorm_eq_one_iff]; exact x.v.isPrime.ne_top
  omega

theorem deg_mul (w w' : x.W) : LocalCorrespondence.LF.deg (w * w') = LocalCorrespondence.LF.deg w + LocalCorrespondence.LF.deg w' := rfl
theorem deg_one : LocalCorrespondence.LF.deg (1 : x.W) = 0 := rfl
theorem deg_inv (w : x.W) : LocalCorrespondence.LF.deg w⁻¹ = - LocalCorrespondence.LF.deg w := rfl

theorem nrm_mul (s : ℂ) (w w' : x.W) : LocalCorrespondence.LF.nrm s (w * w') = LocalCorrespondence.LF.nrm s w * LocalCorrespondence.LF.nrm s w' := by
  unfold LocalCorrespondence.LF.nrm; rw [deg_mul]; push_cast; rw [add_mul, Complex.cpow_add _ _ (q_ne_zero x)]

theorem nrm_one (s : ℂ) : LocalCorrespondence.LF.nrm s (1 : x.W) = 1 := by
  unfold LocalCorrespondence.LF.nrm; rw [deg_one]; simp

theorem nrm_ne_zero (s : ℂ) (w : x.W) : LocalCorrespondence.LF.nrm s w ≠ 0 := by
  unfold LocalCorrespondence.LF.nrm; exact Complex.cpow_ne_zero_iff.2 (Or.inl (q_ne_zero x))

theorem nrm_add (s s' : ℂ) (w : x.W) : LocalCorrespondence.LF.nrm (s + s') w = LocalCorrespondence.LF.nrm s w * LocalCorrespondence.LF.nrm s' w := by
  unfold LocalCorrespondence.LF.nrm; rw [mul_add, Complex.cpow_add _ _ (q_ne_zero x)]

theorem nrm_zero (w : x.W) : LocalCorrespondence.LF.nrm 0 w = 1 := by unfold LocalCorrespondence.LF.nrm; simp

theorem nrm_neg_mul (s : ℂ) (w : x.W) : LocalCorrespondence.LF.nrm s w * LocalCorrespondence.LF.nrm (-s) w = 1 := by
  rw [← nrm_add, add_neg_cancel, nrm_zero]

theorem deg_continuous : Continuous (fun w : x.W => LocalCorrespondence.LF.deg w) := by
  unfold LocalCorrespondence.LF.deg
  exact continuous_toAdd.comp (continuous_snd.comp continuous_subtype_val)

theorem isOpen_deg (P : ℤ → Prop) : IsOpen {w : x.W | P (LocalCorrespondence.LF.deg w)} :=
  (isOpen_discrete {d : ℤ | P d}).preimage deg_continuous

def tw {n : ℕ} (V : WD x n) (s : ℂ) : WD x n where
  ρ := { toFun := fun w => LocalCorrespondence.LF.nrm s w • V.ρ w
         map_one' := by simp [nrm_one]
         map_mul' := fun a b => by rw [map_mul, nrm_mul, smul_mul_smul_comm] }
  N := V.N
  smooth := by
    rw [isOpen_iff_mem_nhds]
    intro w₀ hw₀
    have hU : IsOpen {w : x.W | V.ρ (w₀⁻¹ * w) = 1 ∧ LocalCorrespondence.LF.deg (w₀⁻¹ * w) = 0} := by
      have h1 : IsOpen {w : x.W | V.ρ w = 1 ∧ LocalCorrespondence.LF.deg w = 0} := V.smooth.inter (isOpen_deg (· = 0))
      exact h1.preimage (continuous_const.mul continuous_id)
    refine Filter.mem_of_superset (hU.mem_nhds ⟨by simp, by simp [deg_one]⟩) ?_
    intro w ⟨h1, h2⟩
    have hw : w = w₀ * (w₀⁻¹ * w) := by group
    simp only [Set.mem_ofPred_eq, MonoidHom.coe_mk, OneHom.coe_mk] at hw₀ ⊢
    rw [hw, map_mul, nrm_mul, h1, mul_one]
    have : LocalCorrespondence.LF.nrm s (w₀⁻¹ * w) = 1 := by unfold LocalCorrespondence.LF.nrm; rw [h2]; simp
    rw [this, mul_one, hw₀]
  nil := V.nil
  rel := fun w => by
    simp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [smul_mul_assoc, V.rel w, mul_smul_comm, smul_comm]
  ss := fun w => by
    simp only [MonoidHom.coe_mk, OneHom.coe_mk]
    have : (LocalCorrespondence.LF.nrm s w • V.ρ w).mulVecLin = LocalCorrespondence.LF.nrm s w • (V.ρ w).mulVecLin := by
      ext v i; simp
    rw [this]; exact Module.End.IsSemisimple_smul _ (V.ss w)

@[simp] theorem tw_ρ {n : ℕ} (V : WD x n) (s : ℂ) (w : x.W) : (tw V s).ρ w = LocalCorrespondence.LF.nrm s w • V.ρ w := rfl
@[simp] theorem tw_N {n : ℕ} (V : WD x n) (s : ℂ) : (tw V s).N = V.N := rfl

theorem tw_tr {n : ℕ} (V : WD x n) (s : ℂ) : (tw V s).tr = V.tr * LocalCorrespondence.LF.nrm s := by
  funext w; simp [WD.tr, Matrix.trace_smul, mul_comm]

end loc

section mult
variable {x : LocalCorrespondence.LF}

abbrev eig {n : ℕ} (V : WD x n) (μ : x.W →* ℂˣ) : Submodule ℂ (Fin n → ℂ) :=
  ⨅ w, LinearMap.ker (V.ρ w - (μ w : ℂ) • (1 : LocalCorrespondence.Mat n)).mulVecLin

theorem mult_eq {n : ℕ} (V : WD x n) (μ : x.W →* ℂˣ) : mult V μ = Module.finrank ℂ (eig V μ) := rfl

theorem mem_eig {n : ℕ} (V : WD x n) (μ : x.W →* ℂˣ) (v : Fin n → ℂ) :
    v ∈ eig V μ ↔ ∀ w, V.ρ w *ᵥ v = (μ w : ℂ) • v := by
  simp only [eig, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]

def normQuasiCharacter (s : ℂ) : x.W →* ℂˣ where
  toFun w := Units.mk0 (LocalCorrespondence.LF.nrm s w) (nrm_ne_zero s w)
  map_one' := Units.ext (nrm_one s)
  map_mul' a b := Units.ext (nrm_mul s a b)

@[simp] theorem normQuasiCharacter_val (s : ℂ) (w : x.W) : ((normQuasiCharacter s w : ℂˣ) : ℂ) = LocalCorrespondence.LF.nrm s w := rfl

theorem isOpen_ker_normQuasiCharacter (s : ℂ) : IsOpen {w : x.W | normQuasiCharacter s w = 1} := by
  have : {w : x.W | normQuasiCharacter s w = 1} = {w | (x.q : ℂ) ^ ((LocalCorrespondence.LF.deg w : ℂ) * s) = 1} := by
    ext w; simp [Units.ext_iff, LocalCorrespondence.LF.nrm]
  rw [this]; exact isOpen_deg (fun d => (x.q : ℂ) ^ ((d : ℂ) * s) = 1)

theorem mult_tw {n : ℕ} (T : WD x n) (t : ℂ) : mult (tw T (-t)) 1 = mult T (normQuasiCharacter t) := by
  suffices hs : eig (tw T (-t)) 1 = eig T (normQuasiCharacter t) by rw [mult_eq, mult_eq, hs]
  ext v
  rw [mem_eig, mem_eig]
  have hc := fun w : x.W => nrm_neg_mul t w
  constructor
  · intro h w
    have h1 := h w
    simp only [tw_ρ, Matrix.smul_mulVec, MonoidHom.one_apply, Units.val_one, one_smul] at h1
    simp only [normQuasiCharacter_val]
    calc T.ρ w *ᵥ v = (LocalCorrespondence.LF.nrm t w * LocalCorrespondence.LF.nrm (-t) w) • (T.ρ w *ᵥ v) := by rw [hc w, one_smul]
      _ = LocalCorrespondence.LF.nrm t w • v := by rw [mul_smul, h1]
  · intro h w
    have h1 := h w
    simp only [normQuasiCharacter_val] at h1
    simp only [tw_ρ, Matrix.smul_mulVec, MonoidHom.one_apply, Units.val_one, one_smul, h1, smul_smul]
    rw [mul_comm, hc w, one_smul]

theorem tw_dual {n : ℕ} {V U : WD x n} (h : V.IsDual U) (s : ℂ) : (tw V s).IsDual (tw U (-s)) := by
  obtain ⟨B, hN, hρ⟩ := h
  refine ⟨B, by simpa using hN, fun w => ?_⟩
  simp only [tw_ρ, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hρ w]
  rw [mul_comm, nrm_neg_mul, one_smul]

theorem isTensor_normTwist {n m l : ℕ} {V : WD x n} {V' : WD x m} {T : WD x l} (h : V.IsTensorProductWD V' T) (s : ℂ) :
    V.IsTensorProductWD (tw V' s) (tw T s) := by
  obtain ⟨hl, t, hsp, ht⟩ := h
  refine ⟨hl, t, hsp, fun a b => ⟨by simpa using (ht a b).1, fun w => ?_⟩⟩
  simp only [tw_ρ, Matrix.smul_mulVec, map_smul, (ht a b).2 w]

end mult
end ArtinGaloisProofs.e_l1c
