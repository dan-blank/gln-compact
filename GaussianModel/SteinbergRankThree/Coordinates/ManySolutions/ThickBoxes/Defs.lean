import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.NumberTheory.NumberField.House

noncomputable section

namespace SteinbergRankThree.Coordinates.Many.Thick
open MvPowerSeries

variable {R S P : Type} [CommRing R]

abbrev Series (R : Type) := MvPowerSeries (Fin 3 ⊕ Fin 3) R

abbrev Box (n : ℕ) := Fin 3 → Fin n

def exps {H T : ℕ} (r : Box H × Box T) : Fin 3 ⊕ Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm (Sum.elim (fun j => r.1 j) fun k => r.2 k)

@[simp] theorem exps_inl {H T : ℕ} (r : Box H × Box T) (j) : exps r (.inl j) = r.1 j := rfl

@[simp] theorem exps_inr {H T : ℕ} (r : Box H × Box T) (k) : exps r (.inr k) = r.2 k := rfl

variable (R S) in
structure Grid where
  pos : S → Fin 3 → R
  vel : S → Fin 3 → Fin 3 → R
  ρ : R

def Splits {γ κ ι : Type} (A : S → Matrix κ ι R) (cl : S → γ) (I : Ideal R) (M : ℝ) : Prop :=
  ∃ (cl' : ι → γ) (μ : Type) (_ : Fintype μ) (g : S → Matrix κ μ R) (e : Matrix μ ι R), Fintype.card μ ≤ M ∧
    ∀ s r u, cl s ≠ cl' u → A s r u - (g s * e) r u ∈ I

end SteinbergRankThree.Coordinates.Many.Thick
