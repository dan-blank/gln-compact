import Mathlib

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases

open Filter Topology

noncomputable section

section Defs

variable {L : Type*} [NormedField L]

def finiteCombinations {ι : Type*} (S : Subfield L) (e : ι → L) : Set L :=
  {x | ∃ (s : Finset ι) (la : ι → L), (∀ i ∈ s, la i ∈ S) ∧ x = ∑ i ∈ s, la i * e i}

def orthonormalUpToConstant {ι : Type*} (S : Subfield L) (e : ι → L) (c : ℝ) : Prop :=
  (∀ i, ‖e i‖ ≤ 1) ∧
  ∀ (s : Finset ι) (la : ι → L), (∀ i ∈ s, la i ∈ S) →
    ∀ i ∈ s, ‖la i‖ ≤ c * ‖∑ j ∈ s, la j * e j‖

def normsDistinctModValueGroup {n : ℕ} (F : Subfield L) (x : Fin n → L) : Prop :=
  ∀ i j, i ≠ j → ∀ a ∈ F, ‖x i‖ ≠ ‖a‖ * ‖x j‖

end Defs

def normSumEqMaxOfDistinct (L : Type*) [NormedField L] [IsUltrametricDist L] : Prop :=
  ∀ (F : Subfield L) (n : ℕ) (x : Fin n → L), normsDistinctModValueGroup F x →
    ∀ f : Fin n → L, (∀ i, f i ∈ F) → ‖∑ i, f i * x i‖ = ⨆ i, ‖f i * x i‖

def completionCoordinates (L : Type*) [NormedField L] [IsUltrametricDist L] [CompleteSpace L] : Prop :=
  ∀ (S : Subfield L), IsClosed (S : Set L) → ∀ (ι : Type) (e : ι → L) (c : ℝ),
    orthonormalUpToConstant S e c → ∀ f ∈ closure (finiteCombinations S e),
      ∃ la : ι → L, (∀ i, la i ∈ S) ∧ (∀ i, ‖la i‖ ≤ c * ‖f‖) ∧
        Tendsto (fun i => ‖la i‖) cofinite (𝓝 0) ∧ HasSum (fun i => la i * e i) f ∧
        ∀ la' : ι → L, (∀ i, la' i ∈ S) → HasSum (fun i => la' i * e i) f → la' = la

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases
