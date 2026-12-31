module

public import AbcConjecture.Foundations.Heights.Transfer.Height
public import AbcConjecture.Foundations.Heights.Transfer.HarderNarasimhanProperties
import AbcConjecture.Foundations.Heights.TameOperations.Scale

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights

open HCone
namespace Setup
variable {R : Regime} (S : Setup R)
abbrev ResidueFiltrationFamily := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F
variable {S} {x z : S.X} {w w' w'' : S.ResidueFiltrationFamily}

theorem Red.mv (h : S.Red x w) (g : GroupSeq) : S.Red (g • x) fun p => g p.1 • w p := by
  obtain ⟨y, hy, e⟩ := h
  refine ⟨_, (Rep.mv hy g).1, e.congr_left fun p => ?_⟩
  rw [LeveledPartitionPartyModel.smul_def, Arith.reduceFil_move]
  exact (((S.A.res p.2).isometry_mv (g p.1)).dist_eq _ _).symm
end Setup

end AbcFoundations.Heights
