import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

structure Data where
  R : Type
  [ring : CommRing R]
  M : Type
  [mon : Monoid M]
  HH : Type
  [grp : Group HH]
  ι : Type
  [fin : Fintype ι]
  E : ι → Type
  [addCommGroup₂ : ∀ i, AddCommGroup (E i)]
  [md : ∀ i, Module R (E i)]
  [ff : ∀ i, Module.Free R (E i)]
  [fn : ∀ i, Module.Finite R (E i)]
  act : ∀ i, M →* Module.End R (E i)
  rep : ∀ i, HH →* (E i ≃ₗ[R] E i)
  repV : HH →* Matrix.GeneralLinearGroup (Fin 2) R

attribute [instance] Data.ring Data.mon Data.grp Data.fin Data.addCommGroup₂ Data.md Data.ff Data.fn

variable (D : Data)

def Keeps (k : D.HH) : Prop :=
  ∀ (B : D.M) (i : D.ι),
    LinearMap.trace D.R (D.E i) (D.act i B ∘ₗ (D.rep i k : D.E i →ₗ[D.R] D.E i)) =
      LinearMap.trace D.R (D.E i) (D.act i B)

end Hzk
end G
end PadicSections
