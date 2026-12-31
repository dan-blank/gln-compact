import Motives.AbelianVarieties.Shtukas.Abelian.Order.Defs

noncomputable section
namespace ShtukaTheory.Abelian.Order
open Matrix Polynomial Filter

def Plain (P : ℤ[X]) (σ : GalQ) : Prop := ∀ a : Qbar, aeval a P = 0 → σ a = a

end ShtukaTheory.Abelian.Order
