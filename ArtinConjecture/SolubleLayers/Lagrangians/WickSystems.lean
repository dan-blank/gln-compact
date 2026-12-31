import Mathlib
namespace ArtinSoluble.T
open Finset
variable {ι : Type} [LinearOrder ι]

def eps (a : ι) (J : Finset ι) : ℤ := ∏ b ∈ J, if b < a then -1 else 1
def sh (J K : Finset ι) : ℤ := ∏ a ∈ J, eps a K
def sg (Q J : Finset ι) : ℤ := (-1) ^ (J.card / 2) * sh J (Q \ J)
section
variable {A : Type} [Ring A]
def IsSystem (P : Finset ι → A) : Prop := ∀ J : Finset ι, Odd J.card → P J = 0
def Wick (P : Finset ι → A) : Prop := ∀ Q : Finset ι, Even Q.card → 2 < Q.card → ∀ q ∈ Q,
  ∑ J ∈ Q.powerset with Even J.card ∧ q ∈ J, sg Q J • (P (Q \ J) * P J) = 0
def Within (n : ℕ) (P' P : Finset ι → A) : Prop := ∀ Q : Finset ι, Even Q.card → n < Q.card →
  ∑ J ∈ Q.powerset with Even J.card, sg Q J • (P' (Q \ J) * P J) = 0
def IsAlt {κ : Type} (M : Matrix κ κ A) : Prop := (∀ i, M i i = 0) ∧ ∀ i j, M j i = -M i j
end

variable [Fintype ι] {R : Type} [CommRing R]
abbrev GrassmannAlgebra (R ι : Type) [CommRing R] := ExteriorAlgebra R (ι → R)
def gen (q : ι) : GrassmannAlgebra R ι := ExteriorAlgebra.ι R (Pi.single q 1)
noncomputable def mon : Module.Basis (Finset ι) R (GrassmannAlgebra R ι) := (Pi.basisFun R ι).ExteriorAlgebra
noncomputable def coeff : GrassmannAlgebra R ι ≃ₗ[R] Finset ι → R := mon.equivFun
noncomputable def exp (M : Matrix ι ι R) : GrassmannAlgebra R ι :=
  ((univ.filter fun e : ι × ι => e.1 < e.2).toList.map fun e => 1 + M e.1 e.2 • (gen e.1 * gen e.2 : GrassmannAlgebra R ι)).prod
noncomputable def pf (M : Matrix ι ι R) (J : Finset ι) : R := coeff (exp M) J
end ArtinSoluble.T
