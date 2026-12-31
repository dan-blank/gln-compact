import Mathlib
import ZilberPink.ModularTori.Defs
import ZilberPink.EllipticPowers.Statement
import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.Assembly.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticPowers

open Filter NumberField IsDedekindDomain ZilberPinkModularCurves IsogenyEstimate
open ZilberPinkModular.Z (hyp)
open ZilberPinkTori (td st tdS dg hS)

noncomputable section

variable (E : LegendreCurveWithLattice)

def LatticeEndRing : Subring ℂ where
  carrier := {α | ∀ w ∈ E.L.lattice, α * w ∈ E.L.lattice}
  mul_mem' := fun {a b} ha hb w hw => by rw [mul_assoc]; exact ha _ (hb w hw)
  one_mem' := fun w hw => by rwa [one_mul]
  add_mem' := fun {a b} ha hb w hw => by rw [add_mul]; exact add_mem (ha w hw) (hb w hw)
  zero_mem' := fun w _ => by rw [zero_mul]; exact zero_mem _
  neg_mem' := fun {a} ha w hw => by rw [neg_mul]; exact neg_mem (ha w hw)

def periodLatticeSubmodule : Submodule (LatticeEndRing E) ℂ where
  carrier := E.L.lattice
  add_mem' := fun ha hb => add_mem ha hb
  zero_mem' := zero_mem E.L.lattice
  smul_mem' := fun c _ hx => c.2 _ hx

abbrev TT : Type := ℂ ⧸ periodLatticeSubmodule E

variable {E}

def dot {ι : Type} [Fintype ι] (a : ι → LatticeEndRing E) (P : ι → TT E) : TT E := ∑ i, a i • P i
def dots {ι κ : Type} [Fintype ι] (b : κ → ι → LatticeEndRing E) (P : ι → TT E) : κ → TT E := fun l => dot (b l) P
def Lam {ι : Type} [Fintype ι] (P : ι → TT E) : Submodule (LatticeEndRing E) (ι → LatticeEndRing E) :=
  Submodule.span (LatticeEndRing E) {a | dot a P = 0}
def EntriesBoundedBy {ι : Type} (a : ι → LatticeEndRing E) (S : ℝ) : Prop := ∀ i, ‖(a i : ℂ)‖ ≤ S
def NoSmallOrthogonalEndVector {ι : Type} [Fintype ι] (P : ι → TT E) (S : ℝ) : Prop :=
  ∀ e : ι → LatticeEndRing E, EntriesBoundedBy e S → (∀ a ∈ Lam P, a ⬝ᵥ e = 0) → e = 0
variable (E)

variable {E}

variable (E)

variable {E}

def Proj {n : ℕ} (P : ℕ → Fin n → TT E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → LatticeEndRing E) : Prop :=
  ∃ j0 : ℕ, ∀ᶠ m in hyp, (∀ l, EntriesBoundedBy (A m l) ((X m : ℝ) ^ j0)) ∧
    ∃ q : LatticeEndRing E, q ≠ 0 ∧ ∀ a ∈ Lam (P m), ∑ l, a l • A m l = q • a

variable (E)

def P7 : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → TT E) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) → ∃ A : ℕ → Fin n → Fin n → LatticeEndRing E,
    Proj P X A ∧ ∀ j : ℕ, ∀ᶠ m in hyp, NoSmallOrthogonalEndVector (dots (A m) (P m)) ((X m : ℝ) ^ j)

variable {E}

variable (E)

end

end EllipticPowers
