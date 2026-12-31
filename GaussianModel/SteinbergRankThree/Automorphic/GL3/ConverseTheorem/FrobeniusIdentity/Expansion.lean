import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.FrobeniusIdentity.Defs

namespace AutomorphicGLn.Converse
open Finset

variable {ι A R : Type*} [LinearOrder ι] [AddCommMonoid A] [CommRing R] {s c : Finset ι} {P : List (Finset ι)} {a : ι}

def cycleList : List ι → Multiset (List (Finset ι))
  | [] => {[]}
  | a :: L => (cycleList L).map ({a} :: ·) + ∑ i ∈ L.toFinset, (cycleList L).map (List.map (follow a i))

def cycles (s : Finset ι) : Multiset (List (Finset ι)) := cycleList (s.sort (· ≥ ·))

@[simp] theorem cycles_empty : cycles (∅ : Finset ι) = {[]} := by simp [cycles, cycleList]

structure IsPartition (s : Finset ι) (P : List (Finset ι)) : Prop where
  nonempty : ∀ c ∈ P, c.Nonempty
  subset : ∀ c ∈ P, c ⊆ s
  sum {B : Type} [AddCommMonoid B] (x : ι → B) : (P.map fun c => ∑ i ∈ c, x i).sum = ∑ i ∈ s, x i

variable {g g' : A → ℂ} {x : ι → A} {B δ : ℝ}

end AutomorphicGLn.Converse
