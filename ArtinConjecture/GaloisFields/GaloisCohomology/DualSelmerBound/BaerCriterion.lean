import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.ZMod
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import AbcConjecture.Foundations.WittJets.ExactJets.ConditionalIndependence.Duality
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.DualModuleBound

theorem ext_hom (n : ℕ) [NeZero n] {Y X : Type} [AddCommGroup Y] [AddCommGroup X]
    (hY : ∀ y : Y, n • y = 0) (hX : ∀ x : X, n • x = 0) (f : Y →+ X) (hf : Function.Injective f)
    (h : Y →+ ZMod n) : ∃ H : X →+ ZMod n, ∀ y, H (f y) = h y := by
  let _ : Module (ZMod n) Y := AddCommGroup.zmodModule hY
  let _ : Module (ZMod n) X := AddCommGroup.zmodModule hX
  obtain ⟨H, hH⟩ := (AbcFoundations.WittJets.Conditional.baer_zmod (q := n)).extension_property (f.toZModLinearMap n) hf (h.toZModLinearMap n)
  exact ⟨H.toAddMonoidHom, fun y => LinearMap.congr_fun hH y⟩

theorem divide (n c : ℕ) [NeZero n] {X : Type} [AddCommGroup X] (hX : ∀ x : X, n • x = 0)
    (F : X →+ ZMod n) (hF : ∀ x : X, c • x = 0 → F x = 0) : ∃ H : X →+ ZMod n, ∀ x, H (c • x) = F x := by
  let mc : X →+ X := nsmulAddMonoidHom c
  have hker : mc.ker ≤ F.ker := fun x hx => hF x hx
  let h0 : X ⧸ mc.ker →+ ZMod n := QuotientAddGroup.lift mc.ker F hker
  let e := QuotientAddGroup.quotientKerEquivRange mc
  let h : mc.range →+ ZMod n := h0.comp e.symm.toAddMonoidHom
  obtain ⟨H, hH⟩ := ext_hom n (fun y : mc.range => Subtype.ext (by simp [hX])) hX mc.range.subtype
    Subtype.val_injective h
  refine ⟨H, fun x => ?_⟩
  have := hH ⟨c • x, x, rfl⟩
  show H (mc.range.subtype ⟨c • x, x, rfl⟩) = F x
  rw [this]
  have he : e.symm ⟨c • x, x, rfl⟩ = (x : X ⧸ mc.ker) := by
    rw [AddEquiv.symm_apply_eq]
    rfl
  simp only [h, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, he, h0, QuotientAddGroup.lift_mk]

end ArtinGaloisProofs.DualModuleBound
