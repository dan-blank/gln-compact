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

end ArtinGalois.TTate
