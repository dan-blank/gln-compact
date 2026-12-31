import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusVectorSpace

def FrV (K : Type) (_p : ℕ) : Type := K

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

instance : AddCommGroup (FrV K p) := inferInstanceAs (AddCommGroup K)

instance : Module K (FrV K p) :=
  letI : Module K (FrV K p) := inferInstanceAs (Module K K)
  Module.compHom (FrV K p) (frobenius K p)

def un (x : FrV K p) : K := x

def mk (p : ℕ) (x : K) : FrV K p := x

@[simp] theorem unwrap_mk (x : K) : un (mk p x) = x := rfl
@[simp] theorem mk_unwrap (x : FrV K p) : mk p (un x) = x := rfl
end FrobeniusVectorSpace
end G
end PadicSections
