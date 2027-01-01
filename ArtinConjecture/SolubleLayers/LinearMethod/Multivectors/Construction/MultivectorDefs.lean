import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Statement
import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundaryNeighbourhoods
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Characters
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology Chars
open Blk (H twist IsSec Off Frame)
variable {p : ℕ} [Fact p.Prime] {N : ℕ} {C A G : Type} [CommGroup G] [TopologicalSpace G]
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]

section One
variable (K : PField p) [FiniteDimensional ℚ_[p] K]

def half : ℕ := Module.finrank ℚ_[p] K / 2

def enum (t : Bool) (j : Fin (half K)) : Emb p K := (cmType K t).toList.getD j K.val

variable {K}

def Good (δ : Fin N → Kˣ →ₜ* Aˣ) : Prop :=
  (∀ i, Off (δ i)) ∧ ∀ k : Fin N → ℕ, k ≠ 0 → (∀ i, k i ≤ 2 ^ (N * half K)) → Blk.AvoidsH2Collisions (∏ i, δ i ^ k i)

end One

variable (C) in
abbrev up : Chars G ℂ_[p] →* Chars G C := Chars.map (algebraMap ℂ_[p] C) (norm_algebraMap' C)

variable {V : Type} [Fintype V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)]

variable (K N A) in
abbrev Blocks : Type := ∀ v, Fin N → (K v)ˣ →ₜ* Aˣ

variable (K N) in
abbrev Slot : Type := Σ v, Fin N × Fin (half (K v))

abbrev Multi (δ : Blocks N A K) : Type := MultilinearMap A (fun a : Slot N K => H (δ a.1 a.2.1)) A

variable (β : Blocks N A K) (loc : ∀ v, (K v)ˣ →ₜ* G)

variable (z : Chars G C → ∀ δ : Blocks N A K, Multi δ)

end ArtinSoluble.L.Multivectors
