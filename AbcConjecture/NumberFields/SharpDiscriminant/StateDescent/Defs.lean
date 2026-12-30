module
public import AbcConjecture.NumberFields.SharpDiscriminant.Statements.AuxiliaryPolynomial
public import AbcConjecture.NumberFields.SharpDiscriminant.Statements.RationalSystems

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.StateDescentLemmas
open AbcNumberFields AbcNumberFields.SharpDiscriminant.Core MvPolynomial NumberField IsDedekindDomain

def l1Norm {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

def Small (X b : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop := P.totalDegree ≤ b ∧ l1Norm P ≤ X ^ b

def SmallPoly (X b : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ b ∧ ∀ k, Small X b (q.coeff k)

section Symbols
variable {L : Type} [Field L]

def cuspCoord : Fin 3 → L → L := ![fun x => x, fun x => 1 - x, fun x => x⁻¹]

def cuspDeriv : Fin 3 → L → L := ![fun _ => 1, fun _ => -1, fun x => -(x ^ 2)⁻¹]

structure Symbol (d : ℕ) where
  perm : Equiv.Perm (Fin d)
  coord : Fin 3
  start : Fin d
  frequency₅ : Fin d.factorial
  shift : Bool
deriving DecidableEq, Fintype

variable {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)

def Symbol.Legal (b : Symbol d) : Prop := b.shift = true → (b.frequency₅ : ℕ) = 0

def Symbol.base (b : Symbol d) : L :=
  (∑ j ∈ Finset.range d.factorial, ζ ^ (j * (b.frequency₅ : ℕ)) * cuspCoord b.coord (x ((b.perm ^ j) b.start))) +
    if b.shift then 1 else 0

def Symbol.val (b : Symbol d) : L := b.base ζ x ^ d.factorial

def Symbol.grad (b : Symbol d) : Fin s → L :=
  ∑ j ∈ Finset.range d.factorial,
    (ζ ^ (j * (b.frequency₅ : ℕ)) * cuspDeriv b.coord (x ((b.perm ^ j) b.start))) • g ((b.perm ^ j) b.start)

def jacobian (H : Fin s → Symbol d) : L :=
  (Matrix.of fun a => ((d.factorial : L) / (H a).base ζ x) • (H a).grad ζ x g).det

end Symbols

abbrev Frame (d s : ℕ) := Fin s → Option (Symbol d)

def charCoeff {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) : Fin d → ℚ :=
  fun i => (Algebra.lmul ℚ F x₀).charpoly.coeff i

def HasRelation (X κ : ℕ) {s : ℕ} (t : Fin s → ℚ) : Prop :=
  ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ Small X κ H ∧ aeval t H = 0

structure State (X b s r : ℕ) {d : ℕ} (a : Fin d → ℚ) where
  left : Matrix (Fin s ⊕ Fin r) (Fin d) ℤ
  right : Matrix (Fin d) (Fin s ⊕ Fin r) ℤ
  inv : left * right = 1 ∧ right * left = 1 ∧ (∀ i j, (left i j).natAbs ≤ X ^ b) ∧ ∀ i j, (right i j).natAbs ≤ X ^ b
  scale : ℤ
  scale_spec : scale ≠ 0 ∧ scale.natAbs ≤ X ^ b
  eqn : Fin r → Polynomial (MvPolynomial (Fin s) ℤ)
  eqn_spec : ∀ i, (eqn i).Monic ∧ SmallPoly X b (eqn i) ∧
    (eqn i).eval₂ (aeval fun j => ∑ l, (left (.inl j) l : ℚ) * a l).toRingHom
      (scale * ∑ l, (left (.inr i) l : ℚ) * a l) = 0

def State.coords {X b s r d : ℕ} {a : Fin d → ℚ} (S : State X b s r a) : Fin s → ℚ :=
  fun j => ∑ l, (S.left (.inl j) l : ℚ) * a l

end AbcNumberFields.SharpDiscriminant.StateDescentLemmas
