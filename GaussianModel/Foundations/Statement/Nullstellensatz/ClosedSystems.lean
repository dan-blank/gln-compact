import GaussianModel.Foundations.Statement.Nullstellensatz.MeanField

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois Filter Topology Set

variable {k K L : Lin} [Sited k] [Sited K] [Sited L]

def ExistsFlatSpecialisation : Prop := ∀ (K : Lin) [Tensor K] [Complete K], Rich K → ∀ (P : Spins) (E : Extension K) (ρ : RankOneConstantFlag E.Ω), IsState (P.sites {0}) ρ →
  ∃ (E' : Extension K) (ρ' : RankOneConstantFlag E'.Ω), E'.IsFlat ∧ IsState (P.sites {0}) ρ' ∧
    (∀ b, ρ.LawSupportedIn (Iic b) → ρ'.LawSupportedIn (Iic b)) ∧ entropy ρ ≤ entropy ρ' ∧
    ∀ d C, P.IsTest d C → Flag.pair (P.statePower ρ d) (img E.j.toEmb C) ≤ Flag.pair (P.statePower ρ' d) (img E'.j.toEmb C)

def Family.steps [Complete L] {I : Type} (C : I → RankOneConstantFlag L) : Family (fun _ => I × ℝ) L := fun n a => ((C a.1).above a.2).pow (Fin n)

variable {J : Type} {ι : J → Type} [∀ a, Finite (ι a)]

variable (ι) in
@[reducible] def WordIndex : List J → Type
  | [] => Unit
  | a :: w => WordIndex w × ι a

instance WordIndex.finite : ∀ w, Finite (WordIndex ι w)
  | [] => inferInstanceAs (Finite Unit)
  | a :: w => have := finite w; inferInstanceAs (Finite (WordIndex ι w × ι a))

def Spins.word (P : Spins) (X : ∀ a, L.Sub (ι a)) : ∀ w, L.Sub (WordIndex ι w)
  | [] => ⊤
  | a :: w => (P.word X w).tens (P.copy w.length (X a))

end GaussianFoundations.Nullstellensatz
