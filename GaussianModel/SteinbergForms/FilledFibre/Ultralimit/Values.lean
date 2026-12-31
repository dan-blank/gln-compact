import GaussianModel.SteinbergForms.FilledFibre.Ultralimit.OperatorCopies
import GaussianModel.SteinbergForms.FilledFibre.Ultralimit.StageHypotheses
import GaussianModel.SteinbergForms.FilledFibre.Ultralimit.OreCondition
import GaussianModel.RankTwo.Foundations.Weights.DominatedConvergence
import GaussianModel.RankTwo.Foundations.Weights.Cells
import GaussianModel.RankTwo.Foundations.TypicalSequences.Basic

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Limit Stage
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep IsProj Small)
open Divisor (volume)
variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {I : Type} {𝒰 : Ultrafilter I} {X Λ : Type}

namespace Stages
variable (Z : Stages n K 𝒰 X Λ) (V : ValuedPow 𝒰 1 K) [IsScaled V] (v : Λ) {a b : I → X → Bop K}

def dim (D : Divisor n) : ℕ := ⌈Z.unit * volume D⌉₊ + 1

theorem le_dim (D) : Z.unit * volume D + 1 ≤ Z.dim D := by simp [dim, Nat.le_ceil]

theorem exists_blow {d : ℕ} {e : I → Bop K} {P : ∀ i, K.Map (Fin (Z.copies i)) (Fin d) → Prop} (p : ∀ i, IsProj (e i)) (o : ∀ i, (e i).On Z.core)
    (h : ∀ᶠ i in 𝒰, ∃ u w, Retract (rep _ (e i)) 1 u w ∧ On Z.sites u.graph ∧ On Z.sites w.graph ∧ P i u) :
    ∃ β : Blow 𝒰 Z.copies Z.sites d e, ∀ᶠ i in 𝒰, P i (β.up i) := by
  obtain ⟨s, m, h⟩ := h.exists_mem
  replace h (i) : ∃ u w, On Z.sites u.graph ∧ On Z.sites w.graph ∧ (i ∈ s → Retract (rep _ (e i)) 1 u w ∧ P i u) := by
    by_cases m : i ∈ s
    exacts [let ⟨u, w, a, b, c, d⟩ := h i m; ⟨u, w, b, c, fun _ => ⟨a, d⟩⟩, ⟨0, 0, by sites, by sites, (m · |>.elim)⟩]
  choose u w x y h using h
  exact ⟨⟨u, w, Z.countable, p, fun i => (o i).mono Z.core_subset, x, y, eventually_of_mem m fun i m => (h i m).1⟩, eventually_of_mem m fun i m => (h i m).2⟩

theorem exists_parts : ∃ π : ∀ i, Z.Idx v i → Bop K, (∀ i, Blocks Z.sites (π i) ∧ ∑ j, π i j = 1 ∧ ∀ j, (π i j).rank = (Z.mass v i).prob {j}) ∧
    ∀ E, ∃ β : Blow 𝒰 Z.copies Z.sites (Z.dim E) fun i => ∑ j, Z.block v E i j,
      ∀ᶠ i in 𝒰, ∀ j, (rep _ (π i j)).comp (β.up i) = (β.up i).comp (rep _ (Z.block v E i j)) := by
  obtain ⟨S, s, c, a, b⟩ := exists_half Z.spare
  have l : Z.core ∪ S ⊆ Z.sites := Set.union_subset Z.core_subset (s.trans Set.sdiff_subset)
  choose π o h using fun i => exists_blocks (K := K) (m := fun j => (Z.mass v i).prob {j}) a (by simp)
    (by simpa using ((Z.mass v i).apply_fintype fun _ => 1).symm)
  refine ⟨π, fun i => ⟨⟨(o i).1, fun j => ((o i).on j).mono (s.trans Set.sdiff_subset)⟩, h i⟩, fun E =>
    Z.exists_blow (P := fun i u => ∀ j, (rep _ (π i j)).comp u = u.comp (rep _ (Z.block v E i j))) (fun i => (Z.blocks v E i).proj_sum)
      (fun i => (Z.blocks v E i).on_sum) ((Z.rank_block v E 1 one_pos).mono fun i r => ?_)⟩
  refine exists_retract_blocks ⟨(Z.blocks v E i).1, fun j => On.inl ((Z.blocks v E i).on j)⟩ ⟨(o i).1, fun j => On.inr ((o i).on j)⟩
    (Z.countable.mono l) (Set.sdiff_sdiff ▸ b) l fun j => ?_
  simp only [Nat.card_fin, (h i).2]
  nlinarith [le_of_abs_le (r j), Z.le_dim E, (Z.mass v i).prob_nonneg {j}]

def jets (E) := ((Z.exists_parts v).choose_spec.2 E).choose

abbrev point (j : ∀ i, Z.Idx v i) (i : I) : X := Z.pt v i (j i)

def mean : Weight (I → X) := (Weight.ulim 𝒰 (Z.mass v)).map (Z.point v)

instance : (Z.mean v).IsMean := inferInstanceAs (Weight.map ..).IsMean
instance (i) : Nonempty (Z.Idx v i) := (Z.mass v i).nonempty

include Z in
theorem unbounded : Unbounded (𝒰 : Filter I) := ⟨_, Z.tendsto_copies⟩

end Stages
end SteinbergForms.Filling
