import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PlaneStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FrattiniTrivialStatements
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.LieAlgebra
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.DualBasis
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.Cocycles

noncomputable section
namespace ProPGrothendieck.SO.F
open Module Filter Topology ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.P
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
variable {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p)
theorem derivedGroup_cocycle_lemma {l : Y.Q → ℂ_[p]} : PadicSimpsonCocycles.NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 l ↔ Continuous l ∧ ∀ a b, l (a * b) = l a + l b := by simp [PadicSimpsonCocycles.NodalCurveWithGroup.IsCharacterCocyclePair, continuous_one]
def fdM : Subgroup (MulAut Y.Q) where
  carrier := {k | HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k}
  one_mem' := ⟨continuous_id, by simp, fun u _ => ⟨1, trivial, fun l z => by simpa using Or.inr (by simpa using ((derivedGroup_cocycle_lemma Y).1 z).2 1 1)⟩⟩
  mul_mem' {a b} s t := ⟨s.1.comp t.1, by simp, fun u _ => let ⟨v, _, h⟩ := s.2.2 u trivial; let ⟨w, _, k⟩ := t.2.2 u trivial; ⟨v * a w, trivial, fun l z => by
    have := k (l ∘ a) ((derivedGroup_cocycle_lemma Y).2 ⟨((derivedGroup_cocycle_lemma Y).1 z).1.comp s.1, fun x y => by simp [((derivedGroup_cocycle_lemma Y).1 z).2]⟩)
    rw [((derivedGroup_cocycle_lemma Y).1 z).2]; exact this.trans (by simp [h l z]; ring)⟩⟩
  inv_mem' {a} s := ⟨C.continuous_inv_mulAut_of_t2 s.1, by simp, fun u _ => let ⟨v, _, h⟩ := s.2.2 (a⁻¹ u) trivial; ⟨v⁻¹, trivial, fun l z => by
    have := h l z
    have e := ((derivedGroup_cocycle_lemma Y).1 z).2 v v⁻¹
    have o := ((derivedGroup_cocycle_lemma Y).1 z).2 1 1
    simp at this e o ⊢
    linear_combination -this + p * e - p * o⟩⟩
theorem fd_in (q : Y.Q) : MulAut.conj q ∈ fdM Y := ⟨show Continuous fun z => q * z * q⁻¹ by fun_prop, by simp, fun u _ => ⟨1, trivial, fun l z => by
  have e := ((derivedGroup_cocycle_lemma Y).1 z).2 q q⁻¹
  have o := ((derivedGroup_cocycle_lemma Y).1 z).2 1 1
  rw [mul_inv_cancel] at e
  rw [mul_one] at o
  simp only [MulAut.conj_apply, ((derivedGroup_cocycle_lemma Y).1 z).2]
  linear_combination -e + (p - 1) * o⟩⟩
variable {Y}
variable {k g : MulAut Y.Q} {f f' : Y.Q → ℂ_[p]} {W : Submodule ℂ_[p] (Y.Q → ℂ_[p])}
variable {S : Set Y.Q} (s : ∀ k ∈ fdM Y, ∀ y, k y ∈ S ↔ y ∈ S)
include s
end ProPGrothendieck.SO.F
