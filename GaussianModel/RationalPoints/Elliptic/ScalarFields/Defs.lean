import GaussianModel.RationalPoints.Elliptic.ScalarFields.PointOfLine
import GaussianModel.RationalPoints.Elliptic.ScalarFields.GroupLawIndependence
import GaussianModel.RationalPoints.Elliptic.Sites.HeightsAndLimits

noncomputable section
namespace GaussianFoundations.Points
variable {k k' : Type} [Field k] [Ground k] [Field k'] [Ground k'] {L : Lin} [Module k L.M] [Linear k L] [Module k' L.M] [Linear k' L]

variable (k) in
theorem exists_lPoint_iff {W : L.Sub Unit} {X : L.Sub (Fin 4)} :
    (∃ P : LPoint (M k) L, P.base = W ∧ P line = X) ↔ IsLine {v | (fun _ => v) ∈ W} (X : Set (Fin 4 → L.M)) := by
  refine ⟨by rintro ⟨P, rfl, rfl⟩; exact P.toV.isLine, fun h => ?_⟩
  obtain ⟨P, b, l⟩ := IsLine.exists_vpoint (W := (W.toSubmodule k).comap (.pi fun _ => .id)) (Y := X.toSubmodule k) h
  obtain ⟨Q, w, rfl⟩ := LPoint.exists_toV P W (SetLike.ext_iff.1 b) fun _ => ⟨X, SetLike.ext_iff.1 l⟩
  exact ⟨Q, w, Lin.Sub.ext fun x => Submodule.ext_iff.1 l x⟩

variable (k) in
theorem exists_point_iff {X : L.Sub (Fin 4)} : (∃ P : Point k L, P line = X) ↔ ∀ n, (lineRule n).Holds X := by
  refine .trans ⟨fun ⟨P, h⟩ => ⟨P.toL, rfl, h⟩, fun ⟨P, b, h⟩ => ?_⟩ ((exists_lPoint_iff k (W := ⊤)).trans isLine_iff)
  have : P.Full := ⟨b⟩
  exact ⟨P.toPoint, h⟩

namespace Point
variable {P Q R : Point k L} {P' Q' R' : Point k' L}

theorem holds (P : Point k L) (n) : (lineRule n).Holds (P line) := (exists_point_iff k).1 ⟨P, rfl⟩ n

variable (k') in
def change (P : Point k L) : Point k' L := ((exists_point_iff k').2 P.holds).choose

@[simp] theorem change_line (P : Point k L) : P.change k' line = P line := ((exists_point_iff k').2 P.holds).choose_spec
theorem change_eq_iff : P.change k' = P' ↔ P line = P' line := by simp [Point.ext_iff]
theorem zsmul_congr (h : P line = P' line) (n : ℤ) : (P fun p => line (n • p)) = P' fun p => line (n • p) :=
  (LPoint.Agree.zsmul (P := P.toL) (P' := P'.toL) ⟨.id, .id, h⟩ n).eq

theorem nsmul_congr (h : P line = P' line) (n : ℕ) : (P fun p => line (n • p)) = P' fun p => line (n • p) := by
  simpa using zsmul_congr h n

theorem Joint.add_line (h : Joint ![P, Q]) : (P + Q) line = addLine (P line) (Q line) := by
  obtain ⟨R, _, rfl, rfl⟩ := h.exists_pair
  rw [R.add_point, R.point_line, R.point_line, R.point_line, R.line_add (.fst .id) (.snd .id)]

section
variable [Ranked L] [Degrees L]

theorem tate_congr (h : P line = P' line) : P.tateHeightQuotient = P'.tateHeightQuotient := funext fun r => by rw [tateHeightQuotient, tateHeightQuotient, nsmul_congr h]
theorem canonical_congr (h : P line = P' line) : P.canonical = P'.canonical := by rw [canonical, canonical, tate_congr h]
end

theorem change_add [Tensor L] [Siteless k L] [Siteless k' L] (h : Indep (P line) (Q line)) : (P + Q).change k' = P.change k' + Q.change k' :=
  ext (by rw [change_line, (joint_of_indep h).add_line, (joint_of_indep (by simpa)).add_line, change_line, change_line])

theorem IsSum.change [Tensor L] [Siteless k L] [Siteless k' L] (h : P.IsSum Q R) (p : P line = P' line) (q : Q line = Q' line)
    (r : R line = R' line) : P'.IsSum Q' R' := by
  obtain ⟨i, rfl⟩ := isSum_iff.1 h
  rw [← change_eq_iff] at p q r; subst p q r
  exact isSum_iff.2 ⟨by simpa, change_add i⟩

omit [Linear k L] [Linear k' L] in
theorem IsTurn.change (h : P.IsTurn Q) (i : ∀ v : L.M, (Ground.i : k) • v = (Ground.i : k') • v) (p : P line = P' line) (q : Q line = Q' line) :
    P'.IsTurn Q' := fun v => by rw [← p, ← q, ← i, h]

variable (i : ∀ v : L.M, (Ground.i : k) • v = (Ground.i : k') • v)
include i

end Point
end GaussianFoundations.Points
