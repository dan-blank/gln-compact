import ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.SplitKernel
import ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.MatrixRestriction
noncomputable section
namespace ArtinSoluble.R.Divides.Stalk
open Bundle Matrix RelFitting
open scoped Classical
variable {R S A A' P G I E : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing A'] [Algebra R A] [Algebra S A]
  [Group G] [AddCommGroup E] {u : R} {W : Bundle u P G} (N : Subgroup G) [Fintype (G ⧸ N)] (Q : Finset P)
  {T : Submonoid R} {m n n' : ℕ}

def fin (Q : Finset I) (v : I → G → E) (a : Q × G ⧸ N) : E := v a.1 a.2.out

abbrev K2 := Q.disjSum Q × G ⧸ N

variable (d : (Fin n → S) →ₗ[S] Fin n' → S) (α : (Fin n → S) →ₗ[S] P ⊕ P → G → A) (β : (Fin n' → S) →ₗ[S] P → G → A)

variable {N Q}

variable (W m) in
def IsEqn (t : R) (c : Matrix (K2 N Q) (K2 N Q) R) : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module R E], (∀ x : E, u ^ m • x = 0) →
    (∀ v : P ⊕ P → G → E, W.Mem N Q v → mvec c (fin N _ v) = 0) ∧
      ∀ w : K2 N Q → E, ∃ v, W.Mem N Q v ∧ fin N _ v = t • w - mvec c w

variable {d α β} {t : R} {c : Matrix (K2 N Q) (K2 N Q) R}

variable (hc : IsEqn W m t c) (hu : algebraMap R A (u ^ m) = 0) (mem : ∀ x, W.Mem N Q (α x))
include hc hu mem

end ArtinSoluble.R.Divides.Stalk
