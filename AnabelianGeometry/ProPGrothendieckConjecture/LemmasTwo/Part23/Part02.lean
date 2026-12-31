import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part09
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.WeightOneOccurs

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {F : Q → ℂ_[p]}
theorem d1_mk (c : Continuous F) (m : ∀ x y, F (x * y) = F x + F y) : IsZeroExtendedHom ⊤ F := ⟨c, fun _ h => (h trivial).elim, fun x _ y _ => m x y⟩
section
variable (h : IsZeroExtendedHom ⊤ F)
include h
theorem d1_m (x y : Q) : F (x * y) = F x + F y := h.2.2 x trivial y trivial
end
variable (p Q) in
def d1H : Submodule ℂ_[p] (Q → ℂ_[p]) where
  carrier := {F | IsZeroExtendedHom ⊤ F}
  add_mem' a b := d1_mk (a.1.add b.1) fun x y => by simp only [Pi.add_apply, d1_m a, d1_m b]; ring
  zero_mem' := d1_mk continuous_const fun _ _ => by simp
  smul_mem' c _ a := d1_mk (a.1.const_smul c) fun x y => by simp only [Pi.smul_apply, d1_m a, smul_add]
variable {g n : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p g n Q)
def cuspKillingSubmodule : Submodule ℂ_[p] (Q → ℂ_[p]) where
  carrier := {F | IsZeroExtendedHom ⊤ F ∧ ∀ k, F (S.c k (ofAdd 1)) = 0}
  add_mem' a b := ⟨(d1H p Q).add_mem a.1 b.1, fun k => by simp [a.2 k, b.2 k]⟩
  zero_mem' := ⟨(d1H p Q).zero_mem, fun _ => rfl⟩
  smul_mem' c _ a := ⟨(d1H p Q).smul_mem c a.1, fun k => by simp [a.2 k]⟩
variable [Pf Q]
end ProPGrothendieck.MotivicMarkedExtensions.W
