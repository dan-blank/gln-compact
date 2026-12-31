import GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Duality.Defs
import GaussianModel.FormsAsCovers.SheafTests.Tubes.MirrorCoordinates

noncomputable section

namespace FormsAsCovers.Boundary.Long.Mirror

open Grand Grand.𝔸 Grand.Chain NumberField FormsAsCovers.Tests FormsAsCovers.Tests.Global
open FormsAsCovers.Tube hiding fibre
open Matrix hiding vec diag
open FinitePlaceVanishing (sight density density_pos)
open Grand.Cusp (dual)

variable {n N : ℕ}

theorem dualGL_adelic (x : Global.Frame n) : dualGL (adelic x) = adelic (dual x.1, dual x.2) := by
  refine GeneralLinearGroup.ext fun i j => ?_
  change (adelic x)⁻¹.1 j i = (adelic _).1 i j
  rw [← map_inv, adelic_apply, adelic_apply]; rfl

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {c : Chain n} {x : Global.Frame n}

variable (n) in
theorem exists_gram : ∃ U : GL (Fin n) ℤ, ∀ v, U.1 *ᵥ (coords n).vec v = (coords n).covec v :=
  let e := ((coords n).vec.symm.trans (coords n).covec).toIntLinearEquiv
  ⟨(mulVec_surjective_iff_isUnit (A := LinearMap.toMatrix' e.toLinearMap) |>.1 fun v => ⟨e.symm v, by simp⟩).unit, by simp [e]⟩

variable (n) in
@[irreducible] def gram : GL (Fin n) ℤ := (exists_gram n).choose

theorem gram_vec (v) : (gram n).1 *ᵥ (coords n).vec v = (coords n).covec v := by rw [gram]; exact (exists_gram n).choose_spec v

theorem dual_gram : dual (gram n) = (gram n)⁻¹ := by
  rw [← _root_.inv_inj, inv_inv]
  refine Units.ext <| mulVec_injective <| funext <| (coords n).vec.surjective.forall.2 fun w => dotProduct_eq _ _ <| (coords n).vec.surjective.forall.2 fun v => ?_
  change ((gram n).1ᵀ *ᵥ _) ⬝ᵥ _ = _
  rw [mulVec_transpose, ← dotProduct_mulVec, gram_vec, gram_vec, dotProduct_comm, Coords.pair, Coords.pair, dotProduct_comm]

variable (n) in
def gramFrame : Global.Frame n := (intCastGL ℝ (gram n), intCastGL Zhat (gram n))

def flip (x : Global.Frame n) : Global.Frame n := (gramFrame n)⁻¹ * (dual x.1, dual x.2) * gramFrame n

@[simp] theorem flip_flip : flip (flip x) = x := by
  have (R : Type) [CommRing R] : dual (intCastGL R (gram n)) = (intCastGL R (gram n))⁻¹ := by rw [intCastGL, ← Grand.Cusp.map_dual, dual_gram, map_inv]
  simp [flip, gramFrame, this, mul_assoc]

theorem density_flip : density (flip x).1 = (density x.1)⁻¹ := by
  have : GeneralLinearGroup.det (flip x).1 = (GeneralLinearGroup.det x.1)⁻¹ := by simp [flip]
  have := congrArg Units.val this
  simp only [GeneralLinearGroup.val_det_apply, Units.val_inv_eq_inv_val] at this
  simp [density, this]

variable (n) in
theorem exists_scalar : ∃ a, twist n * dualGL (ratGL (coords n).mat) * adelic (gramFrame n) = multGL n a * ratGL (coords n).mat := by
  obtain ⟨a, e⟩ : ∃ a, ∀ x : 𝓞 (Fld n), fieldLinearForm n (a * x) = (coords n).tr x := by
    obtain ⟨a, e⟩ := ((Algebra.traceForm ℚ (Fld n)).toDual (traceForm_nondegenerate _ _)).surjective
      ((integralBasis (Fld n)).constr ℚ fun i => ((coords n).tr (RingOfIntegers.basis _ i) : ℚ))
    refine ⟨(fdiff n).1⁻¹ * a, fun x => ?_⟩
    rw [fieldLinearForm_eq_trace, mul_assoc, mul_inv_cancel_left₀ (fdiff n).ne_zero]
    refine (LinearMap.congr_fun e x).trans ?_
    conv_rhs => rw [← (RingOfIntegers.basis _).sum_repr x]; simp only [map_sum, map_zsmul]
    simp [Module.Basis.constr_apply_fintype, integralBasis_repr_apply]
  have key : (intCastGL ℚ (gram n)).1 = (coords n).mat.1ᵀ * (twistIn n ℚ).1 * mult n a * (coords n).mat.1 := by
    have (w v : Fin n → ℤ) : ((w ⬝ᵥ (gram n).1 *ᵥ v : ℤ) : ℚ) =
        (fun i => (w i : ℚ)) ⬝ᵥ ((coords n).mat.1ᵀ * (twistIn n ℚ).1 * mult n a * (coords n).mat.1) *ᵥ fun i => (v i : ℚ) := by
      obtain ⟨v, rfl⟩ := (coords n).vec.surjective v
      obtain ⟨w, rfl⟩ := (coords n).vec.surjective w
      simp only [← mulVec_mulVec]
      rw [gram_vec, dotProduct_mulVec, vecMul_transpose, Coords.mat_vec, Coords.mat_vec, mult_restrictionCoordinates, ← fieldLinearForm_dot, dotProduct_comm, Coords.pair, ← e,
        dotProduct_smul, dotProduct_comm]
      simp [dotProduct]
    generalize (coords n).mat.1ᵀ * (twistIn n ℚ).1 * mult n a * (coords n).mat.1 = A at this
    ext i j
    simpa [intCastGL, dotProduct, mulVec, Pi.single_apply] using this (Pi.single i 1) (Pi.single j 1)
  have := HasField.neZero n
  obtain ⟨a, rfl⟩ : IsUnit a := isUnit_iff_ne_zero.2 fun z => (intCastGL ℚ (gram n)).ne_zero (by simp [key, z])
  have k : intCastGL ℚ (gram n) = (dual (coords n).mat)⁻¹ * twistIn n ℚ * unitsMulGL n a * (coords n).mat := Units.ext (by rw [key, ← val_unitsMulGL]; rfl)
  have t : ratGL (twistIn n ℚ) = twist n := GeneralLinearGroup.ext fun i j => by
    change algebraMap ℚ 𝔸 ((twistIn n ℚ).1 i j) = (twistIn n 𝔸).1 i j
    by_cases e : i = j <;> simp [twistIn, e]
  refine ⟨a, ?_⟩
  rw [gramFrame, Tests.Cusp.adelic_int, k, multGL_eq]
  simp only [map_mul, map_inv, t, show ratGL (dual (coords n).mat) = dualGL (ratGL (coords n).mat) from rfl]
  nth_rw 1 [← twist_inv]; group

theorem toGL_flip (m : x ∈ frames n) : Frame.toGL (flip x) = inverseTransposeOverField (Frame.toGL x) := by
  obtain ⟨a, e⟩ := exists_scalar n
  have comm : Commute (inverseTransposeOverField (Frame.toGL x)) (multGL n a) := mem_linearGL.1 (inverseTransposeOverField_mem m) a
  rw [← comm.symm.inv_mul_cancel, ← mul_inv_eq_of_eq_mul e]
  simp only [Frame.toGL, flip, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul adelic, map_inv adelic, ← dualGL_adelic, inverseTransposeOverField_eq, map_mul dualGL,
    map_inv dualGL]
  nth_rw 3 [← twist_inv]; group

theorem flip_mem (m : x ∈ frames n) : flip x ∈ frames n := Subgroup.mem_comap.2 (toGL_flip m ▸ inverseTransposeOverField_mem m)

variable (f : c.IsFixed) (s : Stays (sight c x))
include f s

end FormsAsCovers.Boundary.Long.Mirror
