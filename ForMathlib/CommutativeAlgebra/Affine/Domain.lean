import ForMathlib.CommutativeAlgebra.Localization.Specialization
import ForMathlib.Field.Transcendence.Dimension
import ForMathlib.Field.Embedding
import ForMathlib.Polynomial.Divisibility.Relations

open MvPolynomial Set

universe u v

variable {k : Type u} {ι : Type v} {L : Type*} [Field k] [Field L] [Algebra k L]

variable {A : Type*} [CommRing A]

inductive Ideal.IsIteratedSection : List A → Ideal A → Prop
  | nil (q) : IsIteratedSection [] q
  | cons {l p q f} (cut : IsIteratedSection l p) (prime : p.IsPrime) (le : p ≤ q) (notMem : f ∉ p)
    (mem : f ∈ q) : IsIteratedSection (f :: l) q
