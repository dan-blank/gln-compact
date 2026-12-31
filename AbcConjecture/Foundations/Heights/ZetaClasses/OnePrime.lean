module

public import AbcConjecture.Foundations.Heights.Transfer.ZetaCone

@[expose] public section

open scoped NNReal BigOperators

namespace AbcFoundations.Heights.ZetaClasses
open HCone

def only {σ : Type} (α : σ) : Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
@[simp] theorem only_apply {σ : Type} (α : σ) (u : Unit) : only α u = α := rfl

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : JetTheory.ResData p} {n : ℕ} {ζ : Comb W n} {κ κ₁ : ℝ} {l : ℝ≥0}
  (h : IsZeta ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → NameSampleSpace → ZMod (p ^ n)}
  (hE : Unif fun ω α => E α ω)
include h hE

theorem zeta_single (q : σ × Fin n) (t : ℝ≥0) :
    ζ E (Pi.single q t) = ζ (E ∘ only q.1) (Pi.single ((), q.2) t) := by
  have off : ∀ r : σ × Fin n, r.1 ∉ Set.range (only q.1) → (Pi.single q t : σ × Fin n → ℝ≥0) r = 0 :=
    fun r hr => by rw [Pi.single_eq_of_ne fun e => hr ⟨(), congrArg Prod.fst e.symm⟩]
  rw [h.sub E (only q.1) _ hE off]
  congr 1
  funext r
  simp [Pi.single_apply, Prod.ext_iff]

end AbcFoundations.Heights.ZetaClasses
