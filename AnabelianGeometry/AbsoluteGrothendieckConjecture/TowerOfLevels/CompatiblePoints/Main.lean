import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.VisibleTransport.TransportedVisibility
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.ClassesAtPoint02
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.Clusters02
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.WeightOneLiftBound

namespace AbsoluteGrothendieck.LevelTower.Tt
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.LevelTower.Cl AbsoluteGrothendieck.LevelTower.Vt

theorem tt_konig (α : ℕ → Type) [∀ n, Finite (α n)] [∀ n, Nonempty (α n)] (π : ∀ n, α (n + 1) → α n) :
    ∃ f : ∀ n, α n, ∀ n, π n (f (n + 1)) = f n := by
  classical
  letI : ∀ n, TopologicalSpace (α n) := fun _ => ⊥
  haveI : ∀ n, DiscreteTopology (α n) := fun _ => ⟨rfl⟩
  let C : ℕ → Set (∀ n, α n) := fun n => {f | ∀ i < n, π i (f (i + 1)) = f i}
  have hne : ∀ n (a : α n), ∃ f ∈ C n, f n = a := by
    intro n
    induction n with
    | zero => exact fun a => ⟨Function.update (fun _ => Classical.arbitrary _) 0 a, fun i h => absurd h (by omega),
        Function.update_self ..⟩
    | succ n ih =>
      intro a
      obtain ⟨f, h1, h2⟩ := ih (π n a)
      refine ⟨Function.update f (n + 1) a, fun i hi => ?_, Function.update_self ..⟩
      rw [Function.update_of_ne (show i ≠ n + 1 by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · rw [Function.update_of_ne (show i + 1 ≠ n + 1 by omega)]
        exact h1 i h
      · rw [Function.update_self, h2]
  have hcl : ∀ n, IsClosed (C n) := fun n => by
    simp only [C, Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply _)) (continuous_apply _)
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun n f h i hi => h i (by omega)) (fun n => let ⟨f, h, _⟩ := hne n (Classical.arbitrary _); ⟨f, h⟩)
    (hcl 0).isCompact hcl
  exact ⟨f, fun n => Set.mem_iInter.1 hf (n + 1) n (by omega)⟩

variable {X : Ctx p} {A : Arith X} 

end
end AbsoluteGrothendieck.LevelTower.Tt
