import GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.InfiniteMassComplexes

noncomputable section

namespace FormsAsCovers.Tests
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Mods

theorem Sheaves.Formal.Splits.congr {P ι : Type} {T : Sheaves P} {z Ω : P → ℝ} {G : ι → P → ℝ} {F F' : T.Formal Ω} (s : F.Splits z G)
    (e : ∀ D, T.Eff D → Below D Ω → F.cone D = F'.cone D) : F'.Splits z G := by
  cases s with
  | of i a b c =>
    exact .of i (fun _ x y => e _ x y ▸ a x y) (fun _ x y => e _ x y ▸ b x y) fun l => (c l).imp fun _ h => ⟨h.1, fun _ x y => e _ x y ▸ h.2 _ x y⟩
  | ext t a b => exact .ext (fun _ x y => e _ x y ▸ t _ x y) a b

namespace Cox
set_option backward.isDefEq.respectTransparency false
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} [Module ℝ G] {R : Type} [Ring R] [BigLength R] {y w : Form 𝒜} {X : 𝔸.Large R} {E : Big 𝔸 R}

namespace Big

def Has (Q : 𝔸.Large R → Prop) (E : Big 𝔸 R) : Prop := ∀ X, mk X = E → Q X

end Big
open Big

variable [NeZero r] {P : Type} (K : Cox 𝔸 P) {n₀ : ℕ} (reg : RegularFrom 𝔸 n₀) [Algebra ℚ R] {g a b : G}

end Cox
end FormsAsCovers.Tests
