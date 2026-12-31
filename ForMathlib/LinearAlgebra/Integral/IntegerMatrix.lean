import ForMathlib.Compatibility02.Lemmas
import ForMathlib.Compatibility02.LemmasPart02
later_mathlib

namespace Matrix

instance instIsTorsionFree {m n R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Module.IsTorsionFree R M] : Module.IsTorsionFree R (Matrix m n M) :=
  inferInstanceAs (Module.IsTorsionFree R (m → n → M))

variable {l m n : Type} [Fintype m]

variable [Fintype l]

end Matrix
