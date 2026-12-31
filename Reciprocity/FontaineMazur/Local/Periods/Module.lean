import Reciprocity.FontaineMazur.Local.Periods.Matrix

noncomputable section

open Matrix
open scoped Kronecker

namespace FontaineMazurTheory.Local.Periods

variable {k K R L n : Type} [Field k] [Field K] [Field L] [CommRing R] [IsDomain R] [Algebra k K] [Algebra k R] [Algebra k L]
  [Fintype n] [DecidableEq n]

variable (k K R) in
structure Calculus where
  c : K →ₐ[k] R
  φ : R →ₐ[k] R
  d : R →ₗ[k] R
  leibniz : ∀ x y, d (x * y) = d x * y + x * d y
  φ_c : ∀ x, φ (c x) = c x
  d_c : ∀ x, d (c x) = 0

namespace Calculus

variable (F : Calculus k K R) (A A' Y : Matrix n n R) (Z Φ N : Matrix n n K)

def mat : Matrix n n K →ₐ[k] Matrix n n R := F.c.mapMatrix

structure IsModule : Prop where
  frobenius : A.map F.φ = A * F.mat Φ
  monodromy : A.map F.d = A * F.mat N

variable {F A A' Y Z Φ N} {G Φ' N' : Matrix n n K} {t : R} {q : k}

end Calculus

end FontaineMazurTheory.Local.Periods
