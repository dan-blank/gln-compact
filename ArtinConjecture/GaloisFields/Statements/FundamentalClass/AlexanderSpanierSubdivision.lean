import ArtinConjecture.GaloisFields.Statements.FundamentalClass.CohomologyShortVectors
import ArtinConjecture.GaloisFields.Topology.EquivariantCells.Defs
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.FineTriangulation
open Classical ArtinGalois.HermitianSpaceCohomology Filter Topology

section Sd
variable {V : Type} [AddCommGroup V] [Module ℝ V]
def bary {k : ℕ} (t : Fin (k + 1) → V) : V := ((k : ℝ) + 1)⁻¹ • ∑ i, t i
def coneC {k : ℕ} (b : V) (c : (Fin (k + 1) → V) →₀ ℤ) : (Fin (k + 2) → V) →₀ ℤ :=
  c.mapDomain fun t => (Fin.cons b t : Fin (k + 2) → V)
def bdS {k : ℕ} (t : Fin (k + 2) → V) : (Fin (k + 1) → V) →₀ ℤ :=
  ∑ j : Fin (k + 2), Finsupp.single (t ∘ j.succAbove) ((-1 : ℤ) ^ j.val)
def bdC {k : ℕ} (c : (Fin (k + 2) → V) →₀ ℤ) : (Fin (k + 1) → V) →₀ ℤ := c.sum fun t m => m • bdS t
def sdS : ∀ k : ℕ, (Fin (k + 1) → V) → (Fin (k + 1) → V) →₀ ℤ
  | 0, t => Finsupp.single t 1
  | k + 1, t => coneC (bary t) (∑ j : Fin (k + 2), ((-1 : ℤ) ^ j.val) • sdS k (t ∘ j.succAbove))
def barycentricSubdivisionChain {k : ℕ} (c : (Fin (k + 1) → V) →₀ ℤ) : (Fin (k + 1) → V) →₀ ℤ := c.sum fun t m => m • sdS k t
def hoS : ∀ k : ℕ, (Fin (k + 1) → V) → (Fin (k + 2) → V) →₀ ℤ
  | 0, _ => 0
  | k + 1, t => coneC (bary t) (sdS (k + 1) t - Finsupp.single t 1 -
      ∑ j : Fin (k + 2), ((-1 : ℤ) ^ j.val) • hoS k (t ∘ j.succAbove))
end Sd

def SdBd : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (k : ℕ) (t : Fin (k + 2) → V),
  bdC (sdS (k + 1) t) = barycentricSubdivisionChain (bdS t)
def HoBd : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (k : ℕ) (t : Fin (k + 2) → V),
  bdC (hoS (k + 1) t) = sdS (k + 1) t - Finsupp.single t 1 -
    ∑ j : Fin (k + 2), ((-1 : ℤ) ^ j.val) • hoS k (t ∘ j.succAbove)
def SdHull : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (k : ℕ) (t : Fin (k + 1) → V),
  (∀ s ∈ (sdS k t).support, ∀ i, s i ∈ convexHull ℝ (Set.range t)) ∧
  ∀ s ∈ (hoS k t).support, ∀ i, s i ∈ convexHull ℝ (Set.range t)
def SdNat : Prop := ∀ (V W : Type) [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] (L : V →ₗ[ℝ] W) (k : ℕ)
  (t : Fin (k + 1) → V), sdS k (L ∘ t) = (sdS k t).mapDomain (fun s => L ∘ s) ∧
    hoS k (L ∘ t) = (hoS k t).mapDomain (fun s => L ∘ s)
def SdMesh : Prop := ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ) (t : Fin (k + 1) → V) (D : ℝ),
  (∀ i j, ‖t i - t j‖ ≤ D) → ∀ s ∈ (sdS k t).support, ∀ i j, ‖s i - s j‖ ≤ (k : ℝ) / (k + 1) * D

end ArtinGalois.FineTriangulation
