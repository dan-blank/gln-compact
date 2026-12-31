module

public import AbcConjecture.Foundations.Heights.Transfer.FinitePlace
public import AbcConjecture.Foundations.Heights.Transfer.RealPlace

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights

open HCone
namespace Setup
variable {R : Regime} (S : Setup R)
def place : LimitPlaceIndex → S.LimPlace
  | .fin u => (S.exists_finPlace u).choose
  | .inf u => (S.exists_infPlace u).choose
def pt (u : ℕ → ℕ) : S.Pts → (S.place (.fin u)).B := (S.exists_finPlace u).choose_spec.choose
end Setup

end AbcFoundations.Heights
