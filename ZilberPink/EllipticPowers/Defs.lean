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

def HasRelatedArc {k c e : ℕ} (Z : Set (Fin k → ℂ)) (β : Fin e → ℂ) (a : Fin c → Fin k → ℂ) (p : Fin k → ℂ) : Prop :=
  ∃ (d : ℂ → Fin c × Fin e → ℂ) (ζ : ℂ → Fin k → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧ ζ 0 = p ∧
    ¬ (∀ᶠ t in nhds (0 : ℂ), ζ t = p) ∧
    (∀ᶠ t in nhds (0 : ℂ), ζ t ∈ Z ∧ ∀ l, ∑ j, a l j * ζ t j = ∑ r, β r * d t (l, r)) ∧
    ∀ u u' : Fin c × Fin e, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ᶠ t in nhds (0 : ℂ), MvPolynomial.eval ![d t u, d t u'] H = 0

def IsLocallyAnalyticSet {k : ℕ} (Z : Set (Fin k → ℂ)) : Prop :=
  ∀ p : Fin k → ℂ, ∃ (N : ℕ) (F : Fin N → (Fin k → ℂ) → ℂ), (∀ i, AnalyticAt ℂ (F i) p) ∧
    ∀ᶠ ζ in nhds p, ζ ∈ Z → (∀ i, F i ζ = 0) ∧ ∀ᶠ ζ' in nhds ζ, (∀ i, F i ζ' = 0) → ζ' ∈ Z

def PWa : Prop :=
  ∀ (k c e : ℕ) (Z : Set (Fin k → ℂ)) (β : Fin e → ℂ) (ρ ε : ℝ), IsLocallyAnalyticSet Z → 0 < ε → ∃ c0 : ℝ, ∀ T : ℝ,
    1 ≤ T → ∀ (a : Fin c → Fin k → ℂ) (Sg : Finset (Fin k → ℂ)),
      (∀ ζ ∈ Sg, ζ ∈ Z ∧ ‖ζ‖ ≤ ρ ∧ ∃ d : Fin c × Fin e → ℤ, (∀ u, |(d u : ℝ)| ≤ T) ∧
        ∀ l, ∑ j, a l j * ζ j = ∑ r, β r * (d (l, r) : ℂ)) →
      c0 * T ^ ε < (Sg.card : ℝ) → ∃ p ∈ Sg, HasRelatedArc Z β a p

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
