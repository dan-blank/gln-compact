import GaussianModel.MaassForms.Variety.Divisor.GeneralSection
import GaussianModel.MaassForms.Variety.StableHull.Basic

namespace SteinbergRankThree.Descent.Noether
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Maass.Hulls Filter Topology

section
variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {S₀ S₁ S₂ W C P Q M : Sys Ω} {R : Set Site} {Λ : ℝ}

def IsSquare (k : SubField Ω) (S₀ S₁ S₂ W : Sys Ω) : Prop := ∃ C P Q A : Ω.Sub Unit, (k C ∧ k P ∧ k Q ∧ C ≤ P ∧ C ≤ Q) ∧
  sys C A = S₀ ∧ sys P A = S₁ ∧ sys Q A = S₂ ∧ sys (P ⊔ Q) A = W

namespace IsSquare
variable (h : IsSquare k S₀ S₁ S₂ W)
include h

theorem symm : IsSquare k S₀ S₂ S₁ W := by
  obtain ⟨C, P, Q, A, h, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨C, Q, P, A, by tauto, rfl, rfl, rfl, by rw [sup_comm]⟩

end IsSquare
end

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {S₀ S₁ S₂ W C P Q M X : ∀ n, Sys (Ω n)} {Λ : ℝ}

variable (𝓕) in
structure Alike (X W : ∀ n, Sys (Ω n)) : Prop where
  left : 𝓕.Over X
  right : 𝓕.Over W
  share : Tendsto (fun n => (X n).rank / (W n).rank) 𝓕.𝒰 (𝓝 1)

theorem Alike.refl (x : 𝓕.Over X) : Alike 𝓕 X X := ⟨x, x, tendsto_const_nhds.congr' (x.mono fun _ x => (div_self x.pos.ne').symm)⟩

theorem Alike.mul (a : Alike 𝓕 X W) (b : Alike 𝓕 P M) : Alike 𝓕 (X * P) (W * M) :=
  ⟨a.left.mul b.left, a.right.mul b.right, by simpa [mul_div_mul_comm] using a.share.mul b.share⟩

variable (𝓕) in
structure Square (S₀ S₁ S₂ W : ∀ n, Sys (Ω n)) : Prop where
  bot : Alike 𝓕 S₀ W
  terms : ∀ᶠ n in 𝓕.𝒰, IsSquare (𝓕.const n) (S₀ n) (S₁ n) (S₂ n) (W n)

namespace Square
variable (h : Square 𝓕 S₀ S₁ S₂ W)
include h

theorem symm : Square 𝓕 S₀ S₂ S₁ W := ⟨h.bot, h.terms.mono fun _ => .symm⟩
theorem top : Alike 𝓕 W W := .refl h.bot.right

variable [∀ n, Complete (Ω n)]

end Square
end SteinbergRankThree.Descent.Noether
