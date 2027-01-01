import GaussianModel.QuaternionForms.Threefold.Algebra.Form

noncomputable section
namespace QuaternionForms
open Walls Circles Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal Quaternion

variable {B B' B'' R R' R'' ι ι' ι'' : Type} [NRing B] [NRing R] [Fintype ι] [NRing B'] [NRing R'] [Fintype ι'] [NRing B''] [NRing R''] [Fintype ι'']

def Walls.Circles.Rotates (y' : Pt B') (β : B →ᵣ B') (θ : ℍ ≃ₐ[ℝ] ℍ) : Prop :=
  ∀ {y : Pt B} [y.IsAnchored] {a : Symbol y} {b : Symbol y'}, a.SymbolExtends β b → θ (value y a.circ) = value y' b.circ

open Classical in
@[irreducible] def Pt.rot (y : Pt B') (β : B →ᵣ B') : ℍ ≃ₐ[ℝ] ℍ := if Rotates y β .refl then .refl else epsilon (Rotates y β)

variable {y : Pt B} {y' : Pt B'} {y'' : Pt B''} [y.IsAnchored] [y'.IsAnchored] [y''.IsAnchored]

namespace Pt

@[simp] theorem rot_id : y.rot (.id B) = .refl := by
  rw [rot, ite_eq_left]
  intro z _ a b h
  obtain rfl : y = z := let ⟨_, p, _⟩ := h; (congrArg y.comap p.base).symm.trans p.point
  rw [h.circ_eq]
  rfl

end Pt

end QuaternionForms
