import Functoriality.SmallRank.Statements.SatoTate.Defs
section
open Filter MeasureTheory Equiv Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
def AllG (P : ∀ (R B : Type) [CommRing R] (D : Dat R B) (n : ℕ), Gal D n → Prop) : Prop :=
  ∀ (R B : Type) [CommRing R] (D : Dat R B) (n : ℕ) (g : Gal D n), 2 ≤ n → P R B D n g
section
variable {R B : Type} [CommRing R] {D : Dat R B} {n : ℕ} (g : Gal D n)
def Gal.Key (μ : Measure (T n)) (F : IntLaurentPolynomialRing n) : Prop := F ≠ 0 ∧ (∀ s ∈ g.G, act s F = F) ∧ ∀ w : W n,
  (Nat.card g.G : ℂ) * ∫ t, ((‖ev t (F * g.h)‖ ^ 2 : ℝ) : ℂ) * ev t (laurentMonomial₃ w) ∂μ =
    ∫ t, ((‖ev t (F * Del n ^ g.m)‖ ^ 2 : ℝ) : ℂ) * ev t (laurentMonomial₃ w) ∂dz n
def Gal.IsSignMonomialCocycle (ε : g.G → ℤ) (γ : g.G → W n) : Prop :=
  ∀ s : g.G, (ε s = 1 ∨ ε s = -1) ∧ act s g.h = ε s • (laurentMonomial₃ (γ s) * g.h)
end
def op {n : ℕ} (r i : Fin n) (a : W n → IntLaurentPolynomialRing n) : W n → IntLaurentPolynomialRing n := fun M => a (M + er r) - laurentMonomial₃ (er i) * a M
def RootDvdOfSquareIntegrable : Prop := ∀ (n : ℕ) (i j : Fin n) (p : IntLaurentPolynomialRing n), i ≠ j →
  MemLp (fun t => ev t p / ev t (laurentMonomial₃ (er i) - laurentMonomial₃ (er j))) 2 (dz n) → laurentMonomial₃ (er i) - laurentMonomial₃ (er j) ∣ p
def Pol : Prop := RootDvdOfSquareIntegrable → AllG fun _ _ _ _ n g => MemLp g.u 2 (dz n) → (∃ ε γ, g.IsSignMonomialCocycle ε γ) →
  (∃ (N K : ℕ) (P : IntLaurentPolynomialRing n), 0 < N ∧ ∀ᵐ t ∂dz n, (N : ℂ) * ev t (Del n ^ K) * g.u t = ev t P) → ∃ a, a * g.h = Del n ^ g.m
end SchurFunctorLifts
end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace AntisymmetricSorting
variable {n : ℕ} {blk : Fin n → ℕ}

def PreservesBlocks (blk : Fin n → ℕ) (s : Perm (Fin n)) : Prop := ∀ i, blk (s i) = blk i

theorem PreservesBlocks.one : PreservesBlocks blk 1 := fun _ => rfl

theorem PreservesBlocks.mul {s t : Perm (Fin n)} (hs : PreservesBlocks blk s) (ht : PreservesBlocks blk t) : PreservesBlocks blk (s * t) := fun i => by
  rw [Perm.mul_apply, hs, ht]

theorem PreservesBlocks.inv {s : Perm (Fin n)} (hs : PreservesBlocks blk s) : PreservesBlocks blk s⁻¹ := fun i => by
  have := hs (s⁻¹ i)
  simpa using this.symm

end AntisymmetricSorting
end SchurFunctorLifts
end
end
