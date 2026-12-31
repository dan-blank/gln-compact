import Mathlib
import AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.DegreeOne

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties
namespace FrameSignBilinear

open PadicSections.B

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

def sZ (Φ : C.Frm) (Y : C.Dv) (V : C.CurvePlace₂) : ℤ := Y.sum fun W n => if Φ.lt W V then n else 0

theorem sZ_add (Φ : C.Frm) (Y Y' : C.Dv) (V : C.CurvePlace₂) : sZ Φ (Y + Y') V = sZ Φ Y V + sZ Φ Y' V := by
  unfold sZ
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun W a b => by split_ifs <;> simp)

theorem sZ_sub (Φ : C.Frm) (Y Y' : C.Dv) (V : C.CurvePlace₂) : sZ Φ (Y - Y') V = sZ Φ Y V - sZ Φ Y' V := by
  have := sZ_add Φ (Y - Y') Y' V
  rw [sub_add_cancel] at this
  omega

theorem frameSign_eq_neg_one_zpow (Φ : C.Frm) (Y : C.Dv) (V : C.CurvePlace₂) : Cv.sg Φ Y V = (-1 : Ω) ^ sZ Φ Y V := by
  unfold Cv.sg sZ
  simp only [Finsupp.sum, Finset.sum_filter]

def βZ (Φ : C.Frm) (Df D : C.Dv) : ℤ := D.sum fun V n => n * sZ Φ Df V

theorem signExponentForm_add_right (Φ : C.Frm) (Df D D' : C.Dv) : βZ Φ Df (D + D') = βZ Φ Df D + βZ Φ Df D' := by
  unfold βZ
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun V a b => by ring)

theorem signExponentForm_add_left (Φ : C.Frm) (Df Df' D : C.Dv) : βZ Φ (Df + Df') D = βZ Φ Df D + βZ Φ Df' D := by
  unfold βZ
  simp_rw [sZ_add, mul_add]
  exact Finsupp.sum_add

theorem βZ_single (Φ : C.Frm) (Df : C.Dv) (V : C.CurvePlace₂) : βZ Φ Df (Finsupp.single V 1) = sZ Φ Df V := by
  unfold βZ
  rw [Finsupp.sum_single_index (by simp), one_mul]

def β (Φ : C.Frm) : C.Dv →+ C.Dv →+ ZMod 2 :=
  AddMonoidHom.mk' (fun Df => AddMonoidHom.mk' (fun D => ((βZ Φ Df D : ℤ) : ZMod 2))
    (fun D D' => by rw [signExponentForm_add_right]; push_cast; rfl))
    (fun Df Df' => by
      refine AddMonoidHom.ext fun D => ?_
      show ((βZ Φ (Df + Df') D : ℤ) : ZMod 2) = ((βZ Φ Df D : ℤ) : ZMod 2) + ((βZ Φ Df' D : ℤ) : ZMod 2)
      rw [signExponentForm_add_left]; push_cast; rfl)

theorem sum_deg (hc : C.HasLaurentCoefficients) (Φ : C.Frm) {X : C.Dv} (hX : X ∈ B.DegreeZeroDivisors Ω C.F) :
    ∑ V ∈ X.support, X V = 0 := by
  have h : B.HDiv.deg X = 0 := AddMonoidHom.mem_ker.1 hX
  unfold B.HDiv.deg Finsupp.sum at h
  simp only [Cv.place_deg_eq_one_of_hasLaurentCoefficients hc Φ, Nat.cast_one, mul_one] at h
  exact h

end FrameSignBilinear
end PadicSections.G.ThetaVarieties
