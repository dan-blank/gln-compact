import GaussianModel.AllRanks.TestFunctions.Families
import GaussianModel.AllRanks.TestFunctions.Cutoff
import Mathlib.Topology.PartitionOfUnity

noncomputable section
namespace FormsAsCovers.Boundary
open Grand Grand.Test Filter Topology Set

variable {X : Type} [TopologicalSpace X] {S : Set X}

structure Part (S : Set X) where
  k : ℕ
  pt : Fin k → X
  ω : Fin k → C(X, ℝ)
  mem (i) : pt i ∈ S
  nonneg (i x) : 0 ≤ ω i x
  sum {x} : x ∈ S → ∑ i, ω i x = 1

def Part.Fine (π : Part S) (U : X → Set X) : Prop := ∀ i, tsupport (π.ω i) ⊆ U (π.pt i)

def parts (S : Set X) : Filter (Part S) where
  sets := {A | ∃ U : X → Set X, (∀ a ∈ S, U a ∈ 𝓝 a) ∧ ∀ π : Part S, π.Fine U → π ∈ A}
  univ_sets := ⟨fun _ => univ, by simp⟩
  sets_of_superset := fun ⟨U, a, b⟩ l => ⟨U, a, fun π f => l (b π f)⟩
  inter_sets := fun ⟨U, a, b⟩ ⟨V, c, d⟩ => ⟨U ⊓ V, fun x m => inter_mem (a x m) (c x m),
    fun π f => ⟨b π fun i => (f i).trans inter_subset_left, d π fun i => (f i).trans inter_subset_right⟩⟩

variable {ι : Type} [Fintype ι]

structure IsFamily {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Φ : X → Test ι V) : Prop where
  continuous (y) : Continuous (Φ · y)
  steady {K} : IsCompact K → ∃ N, Steady Φ (𝓟 K) N

abbrev Pairing (X ι : Type) [TopologicalSpace X] [Fintype ι] := Test ι ℝ →ₗ[ℝ] C(X, ℝ) →ₗ[ℝ] ℝ

def IsPairing (S : Set X) (K : Pairing X ι) : Prop :=
  ∀ N ≠ 0, ∃ k, ∃ C ≥ 0, ∀ (φ : Test ι ℝ) (f : C(X, ℝ)), φ.level ∣ N → ∀ B ≥ 0, (∀ x ∈ S, |f x| ≤ B) → |K φ f| ≤ C * φ.seminorm k * B

def riemann (K : Pairing X ι) (Φ : X → Test ι ℝ) (π : Part S) : ℝ := ∑ i, K (Φ (π.pt i)) (π.ω i)

variable {K : Pairing X ι} {Φ : X → Test ι ℝ} {N : ℕ}

def value (S : Set X) (K : Pairing X ι) (Φ : X → Test ι ℝ) : ℝ := limUnder (parts S) (riemann K Φ)

variable [T2Space X] [LocallyCompactSpace X] [FirstCountableTopology X]

end FormsAsCovers.Boundary
