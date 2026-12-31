import AbelianVarieties.PadicPeriodBound.JetGap.Ground
import AbelianVarieties.PadicPeriodBound.JetGap.DeRhamLine
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.UniformVariables.LimitCalculus
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitInequality.Operators
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.MonomialMatrices.Substitution
import AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.Matrices.TransvectionProducts
import Mathlib.LinearAlgebra.Lagrange
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.PeriodBound.Parameters
import AbcConjecture.Foundations.JetTheory.Lifts.PrimeCounting.PrimesInInterval

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundJetGap
open AbcFoundations HCone HeightLimitLattices PeriodBoundGradedLattices
open MumfordTateTateForms MumfordTateTateForms.Q MumfordTateTateForms.T Setup PeriodBoundGradedLattices.Arena

variable {K : IntermediateField ℚ ℂ} {n : ℕ} {J : Type} [Fintype J] {j : J → ℕ}
section
variable {R C : Type} [Fintype R] [DecidableEq R] [Fintype C] {C' : Type} [Fintype C'] {N T : ℕ} {μ : Type} [Fintype μ] [DecidableEq μ]
variable (C' T μ) in
def mo {S : Type} [CommRing S] (k : (Aff R C (ZMod N))ˣ) (h : Aff R C S) : Matrix (Amb R C C' N T μ) (Amb R C C' N T μ) S :=
  kr S k (h.tau C' T ⊗ₖ (1 : Matrix μ μ S))
end

structure Com (Δ : Cusped K n) (Cr : Carrier n j) (s : ℕ) extends Low Cr s where
  P : Pre S
  X : Fix Δ Cr
  F : Fld
  τ : ℕ → ℕ
  τ_top : Tendsto τ S.U atTop
  y_eq : P.y = P.Pl.pt D.κ
  h_eq : ∀ w i, P.h w i = word Δ Cr (S.C i) (X.en w)
  Sp : ∀ i, Split Δ (F.L i) (S.N i)
  nw : ℕ → ℕ
  nw_eq : ∀ᶠ i in (S.U : Filter ℕ), nw i = P.nb i
section
variable {Δ : Cusped K n} {Cr : Carrier n j} {s : ℕ}
structure Lev (A : Arith) (Z : Com Δ Cr s) where
  a : Mu Z.S.reg Z.F
  up : Upper A a.ext Z.P.src Z.P.n
  m : ℕ → ℕ
  H_eq : ∀ᶠ i in (Z.S.U : Filter ℕ), a.H i = Z.τ i * m i ∧ a.H₁ i ≤ m i
  dat : ∀ i, Dat Z.X (Z.S.C i) (Fin (Z.S.J i)) (Z.Sp i) (Z.S.T i) (Z.τ i) (m i) (Z.nw i) (a.μ i) (a.deg i)
abbrev Lev.E {A : Arith} {Z : Com Δ Cr s} (V : Lev A Z) : Big A Δ Cr s :=
  ⟨Z.toLow, ⟨Z.P, V.a.ext, V.up⟩, Z.X, Z.τ, V.m, Z.τ_top, V.H_eq, Z.y_eq, Z.h_eq, Z.Sp, Z.nw, Z.nw_eq, V.dat⟩
end
end PeriodBoundJetGap
