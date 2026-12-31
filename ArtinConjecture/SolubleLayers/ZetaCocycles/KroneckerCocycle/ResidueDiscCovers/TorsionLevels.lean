import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.FractionNorms
noncomputable section
open Filter Topology ArtinSoluble.C.Rec ArtinSoluble.C.Rec.Disc
open scoped Nat
namespace ArtinSoluble.Z.K.ResidueDiscCover
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {ι G V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [T2Space V]

namespace Frame
variable (S : Frame p ι G V) (𝒰 : Subalgebra ℂ_[p] (G → ℂ_[p]))

structure Lvl where
  hol : ∀ f ∈ 𝒰, f ∈ S.D.hol
  max : ∀ f ∈ 𝒰, ∀ r : ℝ, (∀ a, ‖f (S.v a)‖ ≤ r) → ∀ x, ‖f x‖ ≤ r
  Λ : OpenAddSubgroup V
  compact : IsCompact (Λ : Set V)
  R : Set (G → ℂ_[p])
  one : 1 ∈ R
  int : ∀ f ∈ R, f ∈ S.D.int
  good : ∀ f ∈ R, f ∈ 𝒰 ∧ S.Step f ∧ ∀ a b, a - b ∈ Λ → f (S.v a) = f (S.v b)
  flip : ∀ f ∈ R, ∀ a, (fun x => f (S.v a - x)) ∈ R
  t : ι → G → ℂ_[p]
  par : ∀ i, t i ∈ R ∧ t i 0 = 0
  span : ∀ f ∈ R, ∃ g : ι → G → ℂ_[p], (∀ i, g i ∈ R) ∧ ∀ x, f x - f 0 = ∑ i, g i x * t i x
  existsVanishingOnTorsion : ∀ j : ℕ, j ≠ 0 → ∃ Δ ∈ R, Δ 0 = j ^ Fintype.card ι ∧ ∀ a, j • a ∈ Λ → a ∉ Λ → Δ (S.v a) = 0

open scoped Classical

def ind (p : ℕ) [Fact p.Prime] (Λ : OpenAddSubgroup V) (j : ℕ) (x : V) : ℂ_[p] := if j • x ∈ Λ then 1 else 0

variable {j : ℕ} {Ψ ν ν' : V → ℂ_[p]} {f Δ : G → ℂ_[p]} {s s' : Finset V} {r ε : ℝ}

namespace Lvl
variable {S 𝒰} (L : Lvl S 𝒰)

structure Fit (j : ℕ) (Δ : G → ℂ_[p]) : Prop where
  ne : j ≠ 0
  mem : Δ ∈ L.R
  zero : Δ 0 = j ^ Fintype.card ι
  off : ∀ a, j • a ∈ L.Λ → a ∉ L.Λ → Δ (S.v a) = 0

variable {L} (F : L.Fit j Δ) (d : 0 < ‖S.fr 0 1 (ind p L.Λ j)‖)
include F d

end Lvl

end Frame
end ArtinSoluble.Z.K.ResidueDiscCover
