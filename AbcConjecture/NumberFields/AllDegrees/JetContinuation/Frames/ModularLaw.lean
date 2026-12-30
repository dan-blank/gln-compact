import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.Defs

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Frames
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree
open AbcFoundations.WittJets (Normal Near homFiltration)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : JetTheory.ResData p} {n : ℕ}

def oneRow {A : Type} (r : A → Witt p) : Matrix Unit A (Witt p) := Matrix.of fun _ => r

def topIdx (j : Fin n) : Fin n := ⟨n - 1, by have := j.isLt; omega⟩

def ModularLaw (ξ : CombOver W n) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → NameSampleSpace → ZMod (p ^ n)) (V : NameSampleSpace → ZMod (p ^ n)) (v : A → Witt p)
    (j : Fin n), Unif (fun ω α => Sum.elim Z (fun _ : Unit => V) α ω) → IsFrame (oneRow v) →
    (ξ (Sum.elim Z fun _ : Unit => V) (oneRow (Sum.elim v 0)) (Pi.single ((), j) 1) ⊞₂
        ξ (Sum.elim Z fun _ : Unit => V) (oneRow (Sum.elim 0 1))
          (fun q => if (q.2 : ℕ) + j + 2 = n then 1 else 0)) ⊞₂
      ξ (Sum.elim Z fun _ : Unit => V) (oneRow (Sum.elim 0 1)) (Pi.single ((), topIdx j) 1) =
    ξ (Sum.elim Z fun _ : Unit => V) (oneRow (Sum.elim ((p : Witt p) ^ (n - 1 - j) • v) 1))
        (Pi.single ((), topIdx j) 1) ⊞₂
      ξ (Sum.elim Z fun _ : Unit => V) (oneRow (Sum.elim 0 1)) (Pi.single ((), topIdx j) 1)

end AbcNumberFields.DegreeFree.Continued.Frames
