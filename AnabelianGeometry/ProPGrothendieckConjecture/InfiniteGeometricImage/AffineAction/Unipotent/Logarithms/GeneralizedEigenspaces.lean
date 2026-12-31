import Mathlib

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Module Submodule
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {T : End K V} {u b : Submodule K (End K V)} {L : List K} {β γ κ e : K} {v : V} {n : ℕ}
variable (T) in
def kaA : End K (End K V) := LinearMap.mulRight K T - LinearMap.mulLeft K T
variable (T u L b) in
def kaG : Prop := (∀ N ∈ u, kaA T N ∈ u) ∧ (∀ N ∈ b, kaA T N ∈ b) ∧ ∀ N ∈ u, L.foldr (fun κ A => kaA T A - κ • A) N ∈ b
variable [IsAlgClosed K] [FiniteDimensional K V]
variable {r : ℕ} (g : kaG T u b L) (l : b ≤ u ^ 2) (z : u ^ r = ⊥)
include g l
include z
omit g l z
variable {ω : LinearMap.BilinForm K V} (t : ∀ x y, ω (T x) y + ω x (T y) = e * ω x y) (nd : ∀ f : Dual K V, ∃! y, ∀ x, ω x y = f x) (s : ∀ N ∈ u, ∀ x y, ω (N x) y + ω x (N y) = 0)
include t
include nd s
include g l z
omit z
end ProPGrothendieck.SO.A.U
