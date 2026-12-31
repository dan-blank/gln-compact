import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part08
import AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SchreierFormula
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.Main
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part13
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part19
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.ConjugationOnKernel

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension Module Filter Topology Function
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
variable {p : ℕ} [Fact p.Prime]
section
variable {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
variable (p) in
def additiveMapsSubmodule (S : Set G) : Submodule ℂ_[p] (G → ℂ_[p]) where
  carrier := AbsoluteGenusZero.PadicComplexHoms p S
  add_mem' {l l'} a b := ⟨a.1.add b.1, fun x y => by simp only [Pi.add_apply, a.2.1, b.2.1]; ring, fun x m => by simp [a.2.2 x m, b.2.2 x m]⟩
  zero_mem' := ⟨continuous_const, by simp, by simp⟩
  smul_mem' c l a := ⟨a.1.const_smul c, fun x y => by simp only [Pi.smul_apply, a.2.1, smul_add], fun x m => by simp [a.2.2 x m]⟩
variable {S : Set G} {l : G → ℂ_[p]}
theorem lq_one (h : l ∈ AbsoluteGenusZero.PadicComplexHoms p S) : l 1 = 0 := by simpa using h.2.1 1 1
theorem lq_inv (h : l ∈ AbsoluteGenusZero.PadicComplexHoms p S) (x : G) : l x⁻¹ = -l x := eq_neg_of_add_eq_zero_left (by rw [← h.2.1, inv_mul_cancel, lq_one h])
theorem conj_invariant_of_hasTopPowerWeightCofinally (h : l ∈ AbsoluteGenusZero.PadicComplexHoms p S) (a b : G) : l (a * b * a⁻¹) = l b := by rw [h.2.1, h.2.1, lq_inv h]; ring
theorem lq_bij [CompactSpace G] [T2Space G'] {S' : Set G'} (f : G →* G') (fc : Continuous f) (fs : Surjective f) (h1 : ∀ x ∈ S, f x ∈ S') (h2 : ∀ y ∈ S', ∃ x ∈ S, f x = y)
    (hk : ∀ l ∈ AbsoluteGenusZero.PadicComplexHoms p S, ∀ x, f x = 1 → l x = 0) {H : Submodule ℂ_[p] (G → ℂ_[p])} {H' : Submodule ℂ_[p] (G' → ℂ_[p])} (hH : (H : Set (G → ℂ_[p])) = AbsoluteGenusZero.PadicComplexHoms p S)
    (hH' : (H' : Set (G' → ℂ_[p])) = AbsoluteGenusZero.PadicComplexHoms p S') : ∃ Φ : H' ≃ₗ[ℂ_[p]] H, ∀ l x, (Φ l).1 x = l.1 (f x) := by
  have a : ∀ l ∈ H', LinearMap.funLeft ℂ_[p] ℂ_[p] f l ∈ H := fun l m => by
    replace m := hH'.le m
    exact hH.ge ⟨m.1.comp fc, fun x y => by simp [LinearMap.funLeft_apply, m.2.1], fun x k => m.2.2 _ (h1 x k)⟩
  refine ⟨.ofBijective ((LinearMap.funLeft _ _ f).restrict a) ⟨fun l l' e => Subtype.ext (fs.injective_comp_right (congrArg (·.1) e)), fun l => ?_⟩, fun l x => rfl⟩
  have m := hH.le l.2
  have k : ∀ x y, f x = f y → l.1 x = l.1 y := fun x y e => by
    have := hk _ m (x * y⁻¹) (by simp [e])
    rw [m.2.1, lq_inv m] at this
    exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
  have w : ∀ x, l.1 (surjInv fs (f x)) = l.1 x := fun x => k _ _ (surjInv_eq fs _)
  refine ⟨⟨fun y => l.1 (surjInv fs y), hH'.ge ⟨?_, fun x y => ?_, fun y o => ?_⟩⟩, Subtype.ext (funext w)⟩
  · exact (fc.isClosedMap.isQuotientMap fc fs).continuous_iff.2 (by convert m.1 using 1; exact funext w)
  · rw [← m.2.1]; exact k _ _ (by simp [surjInv_eq])
  · obtain ⟨x, a, rfl⟩ := h2 y o
    exact (w x).trans (m.2.2 x a)
end
theorem mulAut_inv_mem_of_finite_index {P : Type} [Group P] (O : Subgroup P) (h0 : O.index ≠ 0) (s : MulAut P) (h : ∀ x ∈ O, s x ∈ O) : ∀ x ∈ O, s⁻¹ x ∈ O := by
  have le : O.map s.toMonoidHom ≤ O := by rintro _ ⟨x, m, rfl⟩; exact h x m
  have i : (O.map s.toMonoidHom).index = O.index := Subgroup.index_map_equiv _ _
  have t := Subgroup.relIndex_mul_index le
  rw [i] at t
  have o : (O.map s.toMonoidHom).relIndex O = 1 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h0) (t.trans (one_mul _).symm)
  intro x m
  obtain ⟨y, k, rfl⟩ := Subgroup.relIndex_eq_one.1 o m
  show s⁻¹ (s y) ∈ O
  rw [MulAut.inv_apply_self]; exact k
end ProPGrothendieck.MotivicMarkedExtensions
