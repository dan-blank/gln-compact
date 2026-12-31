import Mathlib
import AnabelianGeometry.Foundations.Ordinarity.Characters.WeilPairingCharacters
import AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelPowers
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

noncomputable section

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem place_push_autPow (s : ConstantPreservingAut₃ k F) (n : ℕ) (V : HPlace k F) :
    HPlace.push (ConstantPreservingAutPowers.pow s n) V = (HPlace.push s)^[n] V := by
  induction n with
  | zero => exact ConstantPreservingAutPowers.push_one V
  | succ n ih =>
    change HPlace.push (ConstantPreservingAutPowers.mul s (ConstantPreservingAutPowers.pow s n)) V = _
    rw [ConstantPreservingAutPowers.push_mul, ih, Function.iterate_succ_apply']

theorem divisor_push_autMul (s t : ConstantPreservingAut₃ k F) (D : HDiv k F) :
    HDiv.push (ConstantPreservingAutPowers.mul s t) D = HDiv.push s (HDiv.push t D) := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp]
  exact congrArg (Finsupp.mapDomain · D) (funext fun V => ConstantPreservingAutPowers.push_mul s t V)

theorem divisor_push_autOne (D : HDiv k F) : HDiv.push (ConstantPreservingAutPowers.one (k := k) (F := F)) D = D := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  have : HPlace.push (ConstantPreservingAutPowers.one (k := k) (F := F)) = id := funext ConstantPreservingAutPowers.push_one
  rw [this, Finsupp.mapDomain_id]

theorem pic0ClassOfDegZero_eq_of_eq {D D' : HDiv k F} (h : D = D') (hD : D.deg = 0) (hD' : D'.deg = 0) :
    Pic0ClassOfDegZero D hD = Pic0ClassOfDegZero D' hD' := by
  subst h; rfl

theorem pic0_push_pic0ClassOfDegZero (s : ConstantPreservingAut₃ k F) (D : HDiv k F) (hD : D.deg = 0) :
    PicardZero.push placeDegreeAutInvariant_holds s (Pic0ClassOfDegZero D hD) =
      Pic0ClassOfDegZero (HDiv.push s D) (by rw [HDiv.deg_push placeDegreeAutInvariant_holds]; exact hD) := rfl

theorem exists_pic0ClassOfDegZero_eq (x : PicardZero k F) : ∃ (D : HDiv k F) (hD : D.deg = 0), Pic0ClassOfDegZero D hD = x := by
  obtain ⟨⟨D, hD⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨D, hD, rfl⟩

theorem pic0_push_autMul (s t : ConstantPreservingAut₃ k F) (x : PicardZero k F) :
    PicardZero.push placeDegreeAutInvariant_holds (ConstantPreservingAutPowers.mul s t) x =
      PicardZero.push placeDegreeAutInvariant_holds s (PicardZero.push placeDegreeAutInvariant_holds t x) := by
  obtain ⟨D, hD, rfl⟩ := exists_pic0ClassOfDegZero_eq x
  rw [pic0_push_pic0ClassOfDegZero, pic0_push_pic0ClassOfDegZero, pic0_push_pic0ClassOfDegZero]
  exact pic0ClassOfDegZero_eq_of_eq (divisor_push_autMul s t D) _ _

theorem pic0_push_autOne (x : PicardZero k F) :
    PicardZero.push placeDegreeAutInvariant_holds (ConstantPreservingAutPowers.one (k := k) (F := F)) x = x := by
  obtain ⟨D, hD, rfl⟩ := exists_pic0ClassOfDegZero_eq x
  rw [pic0_push_pic0ClassOfDegZero]
  exact pic0ClassOfDegZero_eq_of_eq (divisor_push_autOne D) _ _

theorem pic0_push_autPow (s : ConstantPreservingAut₃ k F) (n : ℕ) (x : PicardZero k F) :
    PicardZero.push placeDegreeAutInvariant_holds (ConstantPreservingAutPowers.pow s n) x = (PicardZero.push placeDegreeAutInvariant_holds s)^[n] x := by
  induction n generalizing x with
  | zero => exact pic0_push_autOne x
  | succ n ih =>
    change PicardZero.push placeDegreeAutInvariant_holds (ConstantPreservingAutPowers.mul s (ConstantPreservingAutPowers.pow s n)) x = _
    rw [pic0_push_autMul, ih, Function.iterate_succ_apply']

end

end O
end PadicSections
