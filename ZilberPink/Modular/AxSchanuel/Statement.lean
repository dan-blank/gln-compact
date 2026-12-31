import Mathlib
import AbelianVarieties.IsogenyEstimate.Multiplicity.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Statements
import ZilberPink.ModularCurves.AxSchanuel.Statements
import ZilberPink.Modular.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.S

noncomputable section

def omega {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K)
    (δ : Derivation C K K) : Fin 3 → K :=
  ![(δ t - IsogenyEstimate.a l * s * δ l) - (δ s + 2 * IsogenyEstimate.a l * r * s * δ l) / s * t +
      (-(δ r + (1 / 2 + IsogenyEstimate.a l * r ^ 2) * δ l) / s) * t ^ 2,
    (δ s + 2 * IsogenyEstimate.a l * r * s * δ l) / s - 2 * (-(δ r + (1 / 2 + IsogenyEstimate.a l * r ^ 2) * δ l) / s) * t,
    -(δ r + (1 / 2 + IsogenyEstimate.a l * r ^ 2) * δ l) / s]

def omegaT {C K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : ι → K)
    (δ : Derivation C K K) : ι → Fin 3 → K :=
  fun i => omega (t i) (l i) (s i) (r i) δ

def DerivationFormSpan (C : Type) {K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K]
    (t l s r : ι → K) : Submodule K (ι → Fin 3 → K) :=
  Submodule.span K (Set.range (omegaT (C := C) t l s r))

def emb (C K ι : Type) [Field C] [Field K] [Algebra C K] : (ι → Fin 3 → C) →ₗ[C] (ι → Fin 3 → K) :=
  ((Algebra.linearMap C K).compLeft (Fin 3)).compLeft ι

def hC (C : Type) {K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K]
    (t l s r : ι → K) : Submodule C (ι → Fin 3 → C) :=
  ((DerivationFormSpan C t l s r).restrictScalars C).comap (emb C K ι)

structure Std (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (ι : Type)
    (t l s r : ι → K) (Ds : Set (Derivation C K K)) : Prop where
  s_ne : ∀ i, s i ≠ 0
  l_ne_zero : ∀ i, l i ≠ 0
  l_ne_one : ∀ i, l i ≠ 1
  t_tr : ∀ i, Transcendental C (t i)
  l_tr : ∀ i, Transcendental C (l i)
  fg : (⊤ : IntermediateField C K).FG
  eqs : ∀ D ∈ Ds, ∀ i, D (t i) = IsogenyEstimate.a (l i) * s i * D (l i) ∧
    D (s i) = -2 * IsogenyEstimate.a (l i) * r i * s i * D (l i) ∧
    D (r i) = -(1 / 2 + IsogenyEstimate.a (l i) * r i ^ 2) * D (l i)
  ne : ∃ D ∈ Ds, D ≠ 0
  ker : ∀ f : K, (∀ D ∈ Ds, D f = 0) → ∃ c : C, algebraMap C K c = f

def R1b : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (A B : Set F),
    (∀ a ∈ A, IsAlgebraic (IntermediateField.adjoin C B) a) → rk C (A ∪ B) = rk C B

def R1c : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (A B : Set F),
    rk C (A ∪ B) = rk C B + rk (IntermediateField.adjoin C B) A

def R1d : Prop :=
  ∀ (C C' F : Type) [Field C] [Field C'] [Field F] [Algebra C C'] [Algebra C' F] [Algebra C F]
    [IsScalarTower C C' F] (A : Set F), rk C' A ≤ rk C A

def R1e : Prop :=
  ∀ (C F F' : Type) [Field C] [Field F] [Field F'] [Algebra C F] [Algebra C F'] (ι : Type)
    (x : ι → F) (y : ι → F'),
    (∀ p : MvPolynomial ι C, MvPolynomial.aeval x p = 0 ↔ MvPolynomial.aeval y p = 0) →
      ∀ S : Set ι, rk C (x '' S) = rk C (y '' S)

def S5 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (Ds : Set (Derivation C K K)),
    Std C K ι t l s r Ds →
    DerivationFormSpan C t l s r = Submodule.span K (emb C K ι '' (hC C t l s r : Set (ι → Fin 3 → C))) →
      ∀ (i : ι) (q : Fin 3 → C), ∃ h ∈ hC C t l s r, h i = q

example : Prop := IsogenyEstimate.M.M2 ∧ IsogenyEstimate.M.M3 ∧ IsogenyEstimate.G.G1i ∧ IsogenyEstimate.G.DerivationExtendsUniquely

end

end ZilberPinkModular.S
