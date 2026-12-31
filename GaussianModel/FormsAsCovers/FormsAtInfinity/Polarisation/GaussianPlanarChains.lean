import GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.PlaceLabels
import GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.ComplexPlanarChain

namespace FormsAsCovers.Infinity.Polar

open Grand Grand.𝔸 NumberField Patch
open Grand.Limit (Divisors)
open Matrix hiding vec

variable {n k : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {i : 𝓞 (Fld n)}

theorem exists_complex_frames (hi : i * i = -1) (e : n = k + k) : ∃ K : Complexify n k, ∀ c : Chain n, c.IsFixed → c.IsPlanar →
    ∀ g : GL (Fin n) 𝔸, Commute g.1 (K.rot.map Int.cast) → IsComplex K (g • FormsAsCovers.Tube.view c 1) := by
  unfold FormsAsCovers.Tube.view
  generalize FormsAsCovers.Tube.coords n = C
  obtain ⟨f, hf⟩ := Patch.exists_gaussian (.mk' (fun v => C.vec (i • C.vec.symm v)) (by simp)) (by simp [smul_smul, hi]) e
  obtain ⟨K, rfl⟩ := exists_complexify f
  have sq : (i : Fld n) * i = -1 := by simpa using congrArg (algebraMap _ (Fld n)) hi
  let u : (Fld n)ˣ := ⟨i, -i, by simp [sq], by simp [sq]⟩
  have comm : mult n i * C.mat.1 = C.mat.1 * K.rot.map Int.cast := ext_of_mulVec_single fun a => by
    have : K.rot.col a = C.vec (i • C.vec.symm (Pi.single a 1)) := K.f.symm_apply_eq.2 (hf _).symm
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_single_one (K.rot.map _), ← int_single a]
    change _ = _ *ᵥ fun l => (K.rot.col a l : ℚ)
    rw [this, C.mat_vec, ← C.vec.apply_symm_apply (Pi.single a 1), C.mat_vec, mult_restrictionCoordinates]
    congr 1; ext; simp
  have rot : (ratGL (C.mat⁻¹ * unitsMulGL n u * C.mat)).1 = K.rot.map Int.cast := by
    change (C.mat⁻¹.1 * (unitsMulGL n u).1 * C.mat.1).map (algebraMap ℚ 𝔸) = _
    rw [show (unitsMulGL n u).1 = mult n i by simp [u], mul_assoc, comm, C.mat.inv_mul_cancel_left]; ext1; simp
  refine ⟨K, fun c fixed planar g h => ?_⟩
  rw [one_mul, ← mul_smul, ← inv_inv (g * _)]
  refine isComplex_of_fixed fixed planar (i := u) (Units.ext (by simp [u]; grind)) ?_
  rw [← rot] at h ⊢
  rw [← h.units_of_val.mul_inv_cancel, multGL_eq]; congr 1; simp [mul_assoc]

end FormsAsCovers.Infinity.Polar
