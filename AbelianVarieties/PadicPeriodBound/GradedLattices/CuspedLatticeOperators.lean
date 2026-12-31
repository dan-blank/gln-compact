import AbelianVarieties.PadicPeriodBound.GradedLattices.LongChainStatements
import AbelianVarieties.MumfordTate.TateForms.Analysis.PuncturedPlane.FramesJetOperators

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
universe u v
open MumfordTateTateForms MumfordTateTateForms.Q Setup Arena

variable {K : IntermediateField ℚ ℂ} {n : ℕ} {J : Type} [Fintype J] {j : J → ℕ}
open Classical in
def unitOrOne₂ {M : Type} [Monoid M] (a : M) : Mˣ := if h : IsUnit a then h.unit else 1
def DistinguishedRowSet (Cr : Carrier n j) : Set Cr.R := {r | r ≠ Cr.sp 1 ∧ r ≠ Cr.sp 2}

section
variable {R C : Type} [Fintype R] [DecidableEq R] [Fintype C] (C' : Type) [Fintype C'] (N T : ℕ) {μ : Type}
abbrev Amb (R C C' : Type) [Fintype R] [DecidableEq R] (N T : ℕ) (μ : Type) :=
  (Aff R C (ZMod N))ˣ × Mon (R × (C ⊕ C')) T × μ
end
structure Low (Cr : Carrier n j) (s : ℕ) : Type 1 where
  Kd : Type
  [fin : Fintype Kd]
  S : Setup Cr.R Kd
  D : Rd S s
  l : ℕ
  k : Cr.R → ℕ → Kd
  sp : D.sp = Cr.sp
  Tp : D.Tp = Set.range Cr.top
  R₁ : D.R₁ = DistinguishedRowSet Cr
  I_eq : D.I = 1
  T_le : ∀ i, S.T i ≤ S.P₀ i
  k_inj : ∀ r r', ∀ c ≤ Cr.lv r, ∀ c' ≤ Cr.lv r', k r c = k r' c' → r = r' ∧ c = c'
  two : 2 ≤ l
  num : ∀ i, D.ν i (Cr.sp 0) = 1 ∧ ∀ r, (r ≠ Cr.sp 0 → D.ν i r * l ^ Cr.co r = S.N i) ∧ ∀ c ≤ Cr.lv r, l ∣ S.M i (k r c) ∧
      S.M i (k r c) * l ^ (Cr.lv r + Cr.co r) = S.N i
attribute [instance] Low.fin
end PeriodBoundGradedLattices
