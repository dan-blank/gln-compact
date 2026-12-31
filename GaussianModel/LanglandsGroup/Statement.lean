import GaussianModel.LanglandsGroup.Defs
import GaussianModel.LanglandsGroup.HardSubspaces.Defs
import GaussianModel.Foundations.Statement.Nullstellensatz.Types
import GaussianModel.Foundations.Statement.FieldOfIntegers
import GaussianModel.Foundations.Integers.PrimeIntervals

namespace LanglandsGroupTheory.Statement
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter
open GaussianFoundations.Nullstellensatz (Family Term)

variable {L L' : Lin} [World L] [World L'] {V : ℕ → Type} {J : Type}

@[simp] noncomputable def value (b : Equiv.Perm Site → Equiv.Perm Site) (A : Family V L) : ∀ {n}, Term V n → L.Sub (Fin n)
  | _, .var i => A _ i
  | _, .top => ⊤
  | _, .inf e e' => value b A e ⊓ value b A e'
  | _, .map f e => (value b A e).map f
  | _, .comap f e => (value b A e).comap f
  | _, .copy g e => perm (b g) (value b A e)

def IsLieCover (K F : SubField L) : Prop := ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G)
  (_ : T2Space G), NoSmallSubgroups G ∧ Nonempty (GalExt K F G)

def CountablyManyCovers : Prop := ∀ (L : Lin) [World L] [Integers.Large L] (Θ : Integers.Theta L),
  {F | IsLieCover Θ.field F}.Countable ∧ ∃ (Z : Flow) (N : Cover Θ Z), IsAbsolute N

structure FrobeniusFacts {Θ : Integers.Theta L} {Z : Flow} (N : Cover Θ Z) : Prop where
  nonempty (p) : ∃ z, IsFrobenius N p z
  conj : IsMorphism N N (.id Z)
  likely [Sheaves L] [Places L] : ∀ᶠ x in likely Θ.primes, (∃ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1) ∧
    ∀ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 → IsFrobenius N x.1 u

end LanglandsGroupTheory.Statement
