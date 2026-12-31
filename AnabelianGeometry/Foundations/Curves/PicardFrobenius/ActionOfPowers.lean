import AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelPowers
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem hDiv_push_mul (s t : ConstantPreservingAut₃ k F) (D : HDiv k F) :
    HDiv.push (ConstantPreservingAutPowers.mul s t) D = HDiv.push s (HDiv.push t D) := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp]
  congr 1

theorem hDiv_push_one (D : HDiv k F) : HDiv.push (ConstantPreservingAutPowers.one (k := k) (F := F)) D = D := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  have : (HPlace.push (ConstantPreservingAutPowers.one (k := k) (F := F))) = id := funext ConstantPreservingAutPowers.push_one
  rw [this, Finsupp.mapDomain_id]

theorem pic0_push_mul_apply (hd : PlaceDegreeAutInvariant.{0}) (s t : ConstantPreservingAut₃ k F) (x : PicardZero k F) :
    PicardZero.push hd (ConstantPreservingAutPowers.mul s t) x = PicardZero.push hd s (PicardZero.push hd t x) := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    simp only [PicardZero.push, QuotientAddGroup.map_mk]
    congr 1
    apply Subtype.ext
    exact hDiv_push_mul s t D.1

theorem pic0_push_one (hd : PlaceDegreeAutInvariant.{0}) (x : PicardZero k F) :
    PicardZero.push hd (ConstantPreservingAutPowers.one (k := k) (F := F)) x = x := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    simp only [PicardZero.push, QuotientAddGroup.map_mk]
    congr 1
    apply Subtype.ext
    exact hDiv_push_one D.1

theorem constantPreservingAut_pow_apply_eq_iterate (s : ConstantPreservingAut₃ k F) (n : ℕ) (x : F) :
    (ConstantPreservingAutPowers.pow s n).σ x = (⇑s.σ)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ConstantPreservingAutPowers.pow_succ_apply, ih, Function.iterate_succ_apply']

theorem constantPreservingAut_pow_apply_algebraMap (s : ConstantPreservingAut₃ k F) (q : ℕ)
    (hs : ∀ c : k, s.σ (algebraMap k F c) = algebraMap k F c ^ q) (n : ℕ) (c : k) :
    (ConstantPreservingAutPowers.pow s n).σ (algebraMap k F c) = algebraMap k F c ^ (q ^ n) := by
  induction n with
  | zero => simp [ConstantPreservingAutPowers.pow_zero_apply]
  | succ n ih =>
    rw [ConstantPreservingAutPowers.pow_succ_apply, ih, ← map_pow, hs, map_pow, ← pow_mul, ← pow_succ]

theorem pow_orb (s : ConstantPreservingAut₃ k F)
    (ho : ∀ x : F, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite) (n : ℕ) (x : F) :
    {y | ∃ m : ℕ, (⇑(ConstantPreservingAutPowers.pow s n).σ)^[m] x = y}.Finite := by
  refine (ho x).subset ?_
  rintro y ⟨m, rfl⟩
  refine ⟨n * m, ?_⟩
  have : (⇑(ConstantPreservingAutPowers.pow s n).σ) = (⇑s.σ)^[n] := funext (constantPreservingAut_pow_apply_eq_iterate s n)
  rw [this, ← Function.iterate_mul]

end G
end PadicSections

end
