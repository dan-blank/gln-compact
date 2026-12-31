import ZilberPink.Shimura.Defs

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.L
open Matrix Complex Finset
variable {n : ℕ} {L : LieLat n} {J₀ : Fin n → ℝ}

variable {R : Type} [Field R] [CharZero R]

variable (L) in
def tht (y : Fin n → R) : Matrix (Fin n) (Fin n) R := 1 + (2 : R) • ad L R y ^ 2
end ShimuraZilberPink.L
