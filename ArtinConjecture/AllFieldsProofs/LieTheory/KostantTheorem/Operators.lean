import ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.SingleBlockDefs
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
namespace KosA

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def pw {d : ℕ} (A : Module.End ℂ V) (φ : Finset (Fin d) → V) : Finset (Fin d) → V := fun S => A (φ S)

def cas {n : ℕ} (E : Fin n → Fin n → Module.End ℂ V) : Module.End ℂ V := ∑ k, ∑ l, E k l * E l k

def cval {n : ℕ} (lam : Fin n → ℤ) : ℤ :=
  ∑ k, lam k ^ 2 + ∑ k, ∑ l, if k < l then lam k - lam l else 0

end KosA
end ArtinAllFieldsProofs.P3_11
