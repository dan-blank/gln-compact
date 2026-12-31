import Mathlib

namespace PadicSections
namespace G

structure KummerUnitHomTrivialOnConstants (k Om D : Type) [Field k] [Field Om] [Algebra k Om] [AddCommGroup D] where
  ka : Omˣ → D
  map_mul : ∀ a b : Omˣ, ka (a * b) = ka a + ka b
  const : ∀ c : k, ∀ h : algebraMap k Om c ≠ 0, ka (Units.mk0 _ h) = 0

variable {k Om D : Type} [Field k] [Field Om] [Algebra k Om] [AddCommGroup D]

def TwoValueLaw (d : KummerUnitHomTrivialOnConstants k Om D) : Prop :=
  ∀ z : Omˣ, ∀ h : (z : Om) - 1 ≠ 0, d.ka z ≠ 0 →
    d.ka (Units.mk0 _ h) = 0 ∨ d.ka (Units.mk0 _ h) = d.ka z

end G
end PadicSections
