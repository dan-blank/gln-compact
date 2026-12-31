import Mathlib

set_option autoImplicit false

noncomputable section
namespace ArtinGalois.TTate
open Classical

section Coch
variable {G M : Type} [Group G] [AddCommGroup M] [DistribMulAction G M]

variable (G M) in
abbrev Coch (n : ℕ) : Type := (Fin n → G) → M

def res {H : Type} [Group H] (φ : H →* G) {n : ℕ} (f : Coch G M n) : (Fin n → H) → M := fun h => f (φ ∘ h)

end Coch

section Cyclic
variable {C : Type} [Group C]

def idx (c : C) (N : ℕ) (x : C) : ℕ := if h : ∃ a, a < N ∧ c ^ a = x then Nat.find h else 0

def carry (c : C) (N : ℕ) (x y : C) : ℤ := if N ≤ idx c N x + idx c N y then 1 else 0

variable {M : Type} [AddCommGroup M] [DistribMulAction C M]

end Cyclic

end ArtinGalois.TTate
