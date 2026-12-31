import GaussianModel.FormsAsCovers.ShtukaGraph.Bands.Main
import GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.Main
import GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.RadialExponents.ThetaProfileExamples
import GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.RadialExponents.FiniteCover
import GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.Main

namespace FormsAsCovers.Graph.GraphEquationExamples

section
open Grand Grand.𝔸 Grand.Chain Real Set FormsAsCovers.Tube NumberField GraphBandOrders
open Matrix hiding vec diag

variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [RankOne n] [IsGauss (Fld n)]

variable (n) in
theorem exists_square' : ∃ R : GL (Fin n) ℝ, |R.1.det| = 1 ∧ Base.IsSquareFrame (ratGL (coords n).mat * Chain.join R 1) ∧ ∀ c : Chain n, c.IsFixed →
    Turns ((Chain.join R 1)⁻¹ • view c 1) ∧ Turns ((Chain.join R 1)⁻¹ • view c 1).mirror := by
  have d := fieldRank_mul_finrank n
  rw [RankOne.out n, one_mul] at d
  obtain e | ⟨e, i, sq⟩ := IsGauss.exists_root (Fld n) <;> obtain rfl := e.symm.trans d
  · have k (c : Chain 1) : Turns c := ⟨fun _ => by simp [show quarter 1 = 0 by ext; simp [quarter]], 1, .inl rfl, by simp⟩
    refine ⟨1, by simp, fun i sq => ?_, fun _ _ => ⟨k _, k _⟩⟩
    obtain ⟨q, k⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 e).2 i.1
    have : q * q = -1 := (algebraMap ℚ (Fld 1)).injective (by rw [map_mul, k, ← Units.val_mul, sq]; simp)
    nlinarith
  obtain ⟨b, o⟩ : IsUnit (i : Fld 2) := by simpa using show i ≠ 0 by rintro rfl; simp at sq
  have int : IsInt _ (acting 2 i) := isInt_mult o
  have S : acting 2 i * acting 2 i = -1 := by simp [acting, ← map_mul, smul_smul, sq]
  generalize acting 2 i = M at S int
  obtain ⟨R, det, comm⟩ : ∃ R : Matrix (Fin 2) (Fin 2) ℝ, |R.det| = 1 ∧ M.map Int.cast * R = R * quarter 2 := by
    have p : (M 0 0 * M 0 0 + M 0 1 * M 1 0 : ℝ) = -1 := by simpa [Matrix.mul_apply] using congrArg (Int.cast (R := ℝ)) (congrFun₂ S 0 0)
    have q : (M 1 0 * M 0 0 + M 1 1 * M 1 0 : ℝ) = 0 := by simpa [Matrix.mul_apply] using congrArg (Int.cast (R := ℝ)) (congrFun₂ S 1 0)
    have z : (M 1 0 : ℝ) ≠ 0 := fun z => by nlinarith [z ▸ p]
    refine ⟨(√|(M 1 0 : ℝ)|)⁻¹ • !![(1 : ℝ), M 0 0; 0, M 1 0], by rw [det_smul]; simp [abs_ne_zero.2 z], ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [quarter, Matrix.mul_apply, p, q]
  let G := GeneralLinearGroup.mkOfDetNeZero R (abs_pos.1 (det ▸ one_pos))
  let J := (Chain.join G 1)⁻¹ * reframe.symm (multGL 2 b) * Chain.join G 1
  have re : (realGL J).1 = quarter 2 := by
    simp only [J, map_mul, map_inv, Chain.join, realGL_joinGL, Units.val_mul, mul_assoc, Units.inv_mul_eq_iff_eq_mul]
    exact .trans (congrArg (fun A : Matrix _ _ 𝔸 => A.map Prod.fst * R) int) comm
  have fin : (finiteGL J).1 = M.map Int.cast := by
    simp only [J, map_mul, map_inv, Chain.join, finiteGL_joinGL, map_one, inv_one, one_mul, mul_one]
    exact congrArg (fun A : Matrix _ _ 𝔸 => A.map Prod.snd) int
  have val (i j) : J.1 i j = (quarter 2 i j, (M i j : 𝔸f)) := Prod.ext (congrFun₂ re i j) (congrFun₂ fin i j)
  have bb : b * b = -1 := Units.ext (by simpa [o] using congrArg (algebraMap (𝓞 (Fld 2)) (Fld 2)) sq)
  have conj (j : (Fld 2)ˣ) : (ratGL (coords 2).mat * Chain.join G 1)⁻¹ * multGL 2 j * (ratGL (coords 2).mat * Chain.join G 1) =
      (Chain.join G 1)⁻¹ * reframe.symm (multGL 2 j) * Chain.join G 1 := by simp only [reframe, MulAut.conj_symm_apply]; group
  have cube : (Chain.join G 1)⁻¹ * reframe.symm (multGL 2 (b * b * b)) * Chain.join G 1 = J * J * J := by simp only [J, map_mul]; group
  have ort : (realGL J).1 ∈ Matrix.orthogonalGroup (Fin 2) ℝ := (Matrix.mem_orthogonalGroup_iff _ _).2 (by
    rw [re]; ext u v; fin_cases u <;> fin_cases v <;> simp [Matrix.mul_apply, quarter])
  have inte : finiteGL J ∈ integralGL (Fin 2) := by
    have : (finiteGL J)⁻¹.1 = (-M).map Int.cast := Units.inv_eq_of_mul_eq_one_right (by rw [fin, ← GraphBandOrders.cast_mul, mul_neg, S, neg_neg]; simp)
    exact mem_integralGL.2 ⟨fun u v => by rw [fin]; exact intCast_mem _ _, fun u v => by rw [this]; exact intCast_mem _ _⟩
  refine ⟨G, det, fun j k => ?_, fun c f => ?_⟩
  · rw [conj]
    obtain q | q := mul_self_eq_mul_self_iff.1 (congrArg Units.val (k.trans bb.symm))
    · rw [Units.ext q]; exact ⟨ort, inte⟩
    rw [show j = b * b * b from Units.ext (by rw [bb]; simpa using q), cube]
    clear_value J
    simp only [map_mul, Units.val_mul]
    exact ⟨mul_mem (mul_mem ort ort) ort, mul_mem (mul_mem inte inte) inte⟩
  have same : Same (J • (Chain.join G 1)⁻¹ • view c 1) ((Chain.join G 1)⁻¹ • view c 1) := by
    convert ((f.same b).smul (1 * ratGL (coords 2).mat)⁻¹).smul (Chain.join G 1)⁻¹ using 1
    · simp only [view, smul_smul, J, reframe, MulAut.conj_symm_apply]; congr 1; group
    · rfl
  obtain ⟨T, sq⟩ := turns_of_same S val same
  have one : absDet J = 1 := by rw [map_mul, map_mul, int.absDet, mul_one, ← map_mul, inv_mul_cancel, map_one]
  have inv : J⁻¹.1 = -J.1 := Units.inv_eq_of_mul_eq_one_right (by rw [mul_neg, sq, neg_neg])
  refine ⟨T, (turns_of_same (M := -Mᵀ) (by simp [← transpose_mul, S]) (fun i j => ?_) (smul_mirror one ▸ same.mirror)).1⟩
  rw [val_dualGL, inv]; simp [val, quarter]


variable [NeZero n]

end

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Grand Base Powers Powers.Bands Filter Real NumberField
open scoped ContDiff

end FormsAsCovers.Graph.GraphEquationExamples
