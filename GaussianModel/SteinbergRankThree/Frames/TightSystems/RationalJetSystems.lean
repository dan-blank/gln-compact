import GaussianModel.SteinbergRankThree.Frames.Conjugates
import GaussianModel.SteinbergRankThree.Frames.Degrees.Basic

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Real

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E α : Profile G} {N A : Ω.Sub Unit} {X Y : Sys Ω} {ε c d d' : ℝ} {t : Finset Φ}

theorem IsJetSys.over (h : v.IsJetSys E X Y) (e : S.IsCell E) (x : X.Over v.const v.field) : Y.Over v.const v.field := by
  obtain ⟨N, A, B, rfl, h, rfl⟩ := h
  obtain ⟨n, a, p⟩ := Sys.over_sys.1 x
  have a := v.field.inf (v.const_le n) a
  exact Sys.over_sys.2 ⟨n, h.field e a, by simpa [h.excess_eq_of_const_of_le e a n inf_le_left]⟩

namespace Symmetries
variable {R : v.Symmetries Φ} {φ : Φ}

variable (R) in
structure IsJetSys (E : Profile G) (X Y : Sys Ω) : Prop where
  «over» : Y.Over R.const R.field
  self : v.IsJetSys E X Y
  conj {φ : Φ} : S.IsCell ((R.scaling φ).app E) → v.IsJetSys ((R.scaling φ).app E) (R.conj φ X) (R.conj φ Y)

variable [v.Pointed]

theorem DegLe.mono (h : R.DegLe t X d) (l : d ≤ d') : R.DegLe t X d' :=
  ⟨h.over, fun {φ} m => (h.le m).mono (mul_le_mul_of_nonneg_left l (R.scale_pos φ).le)⟩

theorem DegLe.mul (x : R.DegLe t X d) (y : R.DegLe t Y d') : R.DegLe t (X * Y) (d + d') :=
  ⟨x.over.mul y.over, fun {φ} m => by rw [R.conj_mul φ x.over y.over, mul_add]; exact (x.le m).mul (y.le m)⟩

theorem DegLe.pow (x : R.DegLe t X d) (n : ℕ) : R.DegLe t (X ^ n) (n * d) :=
  ⟨x.over.pow n, fun {φ} m => by rw [R.conj_pow φ x.over, mul_left_comm]; exact (x.le m).pow n⟩

end Symmetries
end SteinbergRankThree.Surface.Var
