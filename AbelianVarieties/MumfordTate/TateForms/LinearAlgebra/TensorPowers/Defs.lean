import AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.TensorPowers.Defs02

open Matrix

namespace MumfordTateTateForms

def slotwiseTensorAction {n r : ℕ} {S : Type} [CommRing S] (M : Fin r → Matrix (Fin n) (Fin n) S) (v : (Fin r → Fin n) → S) :
    (Fin r → Fin n) → S := fun x => ∑ b : Fin r → Fin n, (∏ s, M s (x s) (b s)) * v b

end MumfordTateTateForms
