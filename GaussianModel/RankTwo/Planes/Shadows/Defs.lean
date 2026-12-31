import GaussianModel.Foundations.Sheaves.Reduction.Main
import GaussianModel.Foundations.Sheaves.Main
import GaussianModel.RankTwo.Planes.BoundedLines.ReductionFamily

noncomputable section
namespace RankTwoForms.Planes.Shadow
open GaussianFoundations Lin.Sub
open scoped BigOperators
variable {L : Lin} [World L] {T : Type} [Fintype T] {J : Set Site}

def marked {K : Lin} (κ : Type) [Finite κ] (X : T → K.Sub Unit) : K.Sub (T × κ) := pi fun t => (X t).pow κ

def Vary {α : Type*} [Preorder α] (h : ℝ) (f g : α → ℝ) : Prop :=
  ∃ u v : α → ℝ, Antitone u ∧ Antitone v ∧ ∀ x, u x ∈ Set.Icc 0 h ∧ v x ∈ Set.Icc 0 h ∧ f x + u x = g x + v x

variable (T J) in
abbrev Marks (V : L.Div) := {X : T → (Red V).Sub Unit // ∀ t, RedOn V Jᶜ (X t)}

variable (L T J) in
structure Code where
  κ : Type
  [finite : Finite κ]
  unit : ℝ
  sub : L.Sub (T × κ)
  low (V : L.Div) : (Red V).Sub (T × κ)
  unit_pos : 0 < unit
  on : On J sub
  bdl : Bdl sub
  rk_cell (t) : rk (sub.map (.pull (t, ·))) ≤ unit / Fintype.card T
  low_le (V) : low V ≤ red V sub

namespace Code
variable (c c' : Code L T J) (V : L.Div)

instance : Finite c.κ := c.finite

def sols (X : T → L.Sub Unit) : ℝ := rk (c.sub ⊓ marked c.κ X) / c.unit

def test (X : T → (Red V).Sub Unit) : ℝ := exc (c.low V) (marked c.κ X) / c.unit

def loss : ℝ := (rk c.sub - rk (c.low V)) / c.unit

def Close (h : ℝ) : Prop := Vary h (fun X : Marks T J V => c.test V X) (c'.test V ·)

end Code

end RankTwoForms.Planes.Shadow
