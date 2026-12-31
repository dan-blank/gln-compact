import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Fractions.Main
noncomputable section
open Filter Topology ArtinSoluble.C.Rec ArtinSoluble.C.Rec.Disc
open scoped Nat
namespace ArtinSoluble.Z.K.ResidueDiscCover
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {ι G V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [T2Space V]

variable (p ι G V) in
structure Frame where
  D : Disc p ι G
  v : V →+ G
  q : ι → G →+ ℂ_[p]
  zeros : D.IsZeros (fun i => q i) v
  mor : ∀ y (j : ℕ), j ≠ 0 → D.IsMor D ⊤ (y + j • ·) ∧ ∃ ψ, D.IsMor D ⊤ ψ ∧ ∀ x, y + j • ψ x = x ∧ ψ (y + j • x) = x
  homeo : ∀ j : ℕ, j ≠ 0 → IsHomeomorph fun a : V => j • a
  rad_zero : D.rad 0 = 0
  m : ℕ
  m_ne : m ≠ 0
  m_lt : ‖(m : ℂ_[p])‖ < 1
  contract : ∀ x, D.rad (m • x) ≤ D.rad x ^ 2
  Λ : OpenAddSubgroup V
  compact : IsCompact (Λ : Set V)

namespace Frame
variable (S : Frame p ι G V) {Ψ : V → ℂ_[p]} {g : G → ℂ_[p]} {j : ℕ} {ρ : ℝ} (e : ι → ℕ)

variable (p V) in
def locallyConstantCompactSupport : Submodule ℂ_[p] (V → ℂ_[p]) where
  carrier := {Ψ | IsLocallyConstant Ψ ∧ HasCompactSupport Ψ}
  zero_mem' := ⟨.const 0, .zero⟩
  add_mem' a b := ⟨a.1.add b.1, a.2.add b.2⟩
  smul_mem' c _ h := ⟨h.1.comp (c * ·), h.2.comp_left (g := (c * ·)) (mul_zero c)⟩

def fr (g : G → ℂ_[p]) : (V → ℂ_[p]) →ₗ[ℂ_[p]] M p ι :=
  Classical.epsilon fun l => ∀ Ψ ∈ locallyConstantCompactSupport p V, l Ψ = S.D.frac (fun i => ⇑(S.q i) ^ (e i + 1)) S.v Ψ g 1

def ball (a : V) (N : ℕ) : Set V := (a + S.m ^ N • ·) '' S.Λ

def Flat (g : G → ℂ_[p]) (y : G) (r : ℕ) : Prop :=
  ∀ ρ < 1, ∃ C, ∀ᶠ N : ℕ in atTop, ∀ x, S.D.rad x ≤ ρ → ‖g (y + S.m ^ N • x)‖ ≤ C * (‖(S.m : ℂ_[p])‖ ^ N) ^ r

def Step (g : G → ℂ_[p]) : Prop := ∀ Ψ ∈ locallyConstantCompactSupport p V, S.D.mul g (S.fr 0 1 Ψ) = S.fr 0 1 (g ∘ S.v * Ψ)

end Frame
end ArtinSoluble.Z.K.ResidueDiscCover
