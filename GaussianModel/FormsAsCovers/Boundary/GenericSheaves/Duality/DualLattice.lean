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

variable (f : c.IsFixed) (s : Stays (sight c x))
include f s

end FormsAsCovers.Boundary.Long.Mirror
