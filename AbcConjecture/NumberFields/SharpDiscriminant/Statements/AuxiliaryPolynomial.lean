module
public import AbcConjecture.Preliminaries.WittJets.Defs
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Defs

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Aux
open MvPolynomial WittJetsTheory AbcFoundations.WittJets.WittPolynomials
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

structure Deg (R : Type) [CommRing R] [Algebra K R] (s H : ℕ) where
  F : ℕ → Submodule K R
  mono : Monotone F
  one : (1 : R) ∈ F 0
  mul : ∀ {a b x y}, x ∈ F a → y ∈ F b → x * y ∈ F (a + b)
  fin : ∀ D, Module.Finite K (F D) ∧ Module.finrank K (F D) ≤ H * (D + 1) ^ s
abbrev JetPolynomial₂ (R : Type) [CommRing R] (s m : ℕ) := MvPolynomial (Fin s × Fin m) R
def wD {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) : ℕ := if v.1 = i then p ^ (v.2 + 1 : ℕ) else 0
def wW {s m : ℕ} (v : Fin s × Fin m) : ℕ := (v.2 + 1) * p ^ (v.2 + 1 : ℕ)
def ev0 {R σ : Type} [CommRing R] [Algebra K R] (x : σ → R) (P : MvPolynomial σ (WittVector p K)) : R :=
  eval₂ ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K))) x P
def evW {A σ : Type} [CommRing A] [Algebra K A] (x : σ → WittVector p A) (P : MvPolynomial σ (WittVector p K)) : WittVector p A :=
  eval₂ (WittJetsTheory.cst p K A) x P
def vec {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) : WittVector p A :=
  WittVector.mk p fun j => match j with | 0 => x₀ | j + 1 => if h : j < m then y ⟨j, h⟩ else 0
structure Edge {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : Deg K R s H) (g : ℕ) (y : R) (ξ : Fin s → R) where
  i₀ : Fin s
  P : MvPolynomial (Option (Fin s)) (WittVector p K)
  u : R
  u' : R
  deg : P.totalDegree < g
  mem : y ∈ Φ.F 1 ∧ (∀ i, ξ i ∈ Φ.F 1) ∧ u ∈ Φ.F 1 ∧ u' ∈ Φ.F 1
  zero : ev0 p K (fun o : Option (Fin s) => o.elim y ξ) P = 0
  hu : u * ev0 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none P) = 1
  hu' : u' * ev0 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i₀) P) = 1
def Edge.M {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : Deg K R s H} {g : ℕ} {y : R} {ξ : Fin s → R} (E : Edge p K Φ g y ξ) : R := -(E.u * ev0 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P))
def Edge.M' {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : Deg K R s H} {g : ℕ} {y : R} {ξ : Fin s → R} (E : Edge p K Φ g y ξ) : R := -(E.u' * ev0 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none E.P))
def chartZ (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) : JetPolynomial₂ R s m →ₐ[R] JetPolynomial₂ R s m :=
  aeval fun v => ((vec p (A := JetPolynomial₂ R s m) 1 (fun j => X (i₀, j)) ^ (e v.1 % (p : ℤ) ^ m).toNat *
    (if v.1 = i₀ then 1 else vec p (A := JetPolynomial₂ R s m) 1 fun j => X (v.1, j)) : WittVector p (JetPolynomial₂ R s m))).coeff (v.2 + 1)

end AbcNumberFields.SharpDiscriminant.Aux
