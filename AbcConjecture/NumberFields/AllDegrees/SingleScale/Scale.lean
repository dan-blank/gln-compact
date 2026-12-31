import AbcConjecture.NumberFields.AllDegrees.SingleScale.JetLiftStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF HatAt)
open AbcNumberFields.E.Scale (app shA Sep)
open AbcNumberFields.E.Scale (wtN AdmissibleWeights)
open AbcNumberFields.G (Blk BlockVariableName)

structure Ctx (A : Host) (n : ℕ) where
  S : Window A n
  r : ℕ
  s : Fin r → A.O
  x : ℝ
  J : ℝ
  Q : ℕ
  π : ℝ
  μ : ℝ
  D₀ : ℝ
  D₁ : ℝ
  zX : ℝ
  zW : ℝ
  ρ : ℕ
  ρ₀ : ℕ
  ρ₁ : ℕ
  k : ℕ
  j₀ : ℕ

class Kind (σ : Type) where
  int : σ → Bool
def shV {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → Finset (Fin r) → ℤ)
    (v : σ × Finset (Fin r) → ℤ) : σ × Finset (Fin r) → ℤ :=
  fun l => v l + ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0

namespace Ctx
variable {A : Host} {n : ℕ} (K : Ctx A n)
abbrev C : Type := Finset (Fin K.r)
def lam : ℝ := K.S.lam
def er (i : ℕ) : ℝ := K.S.lam / (K.Q : ℝ) ^ i
def L : ℝ := K.J / (K.Q : ℝ) ^ 13
def sig : ℝ := √K.S.κ
def row (b : Bool) (I : K.C) : A.O := if b then (if I = ∅ then 1 else 0) else jetRow K.s ∅ I
def val (c : K.C → ℤ) : A.O := ∑ I, (c I : A.O) * jetRow K.s ∅ I
def rows (σ : Type) [DecidableEq σ] [Kind σ] (α : σ) (l : σ × K.C) : A.O := if l.1 = α then K.row (Kind.int α) l.2 else 0
def fl {σ : Type} (z : σ → ℝ) (l : σ × K.C) : ℝ := z l.1 + offset K.x l.2
def Size (b : Bool) (z : ℝ) : Prop := if b then z = K.zX else ∃ i : ℕ, i ≤ K.Q ^ 13 + 1 ∧ z = K.zW + i * K.L
def Mild (c : ℕ) (y : A.M.F) : Prop := A.Obj (c * K.ρ) (c * K.D₀) y
def IsSmallCurveLabel (y : A.M.F) : Prop := A.Obj K.ρ₀ K.D₁ y
def Mid (y : A.M.F) : Prop := A.Obj (K.Q ^ 10 * K.ρ) ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) y
def IsStandardRepresentative {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] (Z : 𝒜 → IVar) (w : σ → 𝒜 → A.O) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e : ℝ) (i c : ℕ) : Prop := K.Mild c y ∧ K.S.IsRep Z w a y e (i * K.π) (c * K.μ)
def hgt {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ := ∑ α, Heights.mass n K.S.κ (fun j => a (α, j)) * z α

structure Nums : Prop where
  Q_ge : 100 ≤ K.Q
  n_pos : 0 < n
  n_le : n ≤ K.Q
  J_ge : (K.Q : ℝ) ^ 60 ≤ K.J
  lam_ge : (K.Q : ℝ) ^ 60 ≤ K.lam
  kap : K.lam ^ 2 / 3 ≤ K.S.κ ∧ K.S.κ ≤ 2 / 5 * K.lam ^ 2
  tr : K.S.tr ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.S.η ≤ 1 / (K.Q : ℝ) ^ 60
  mg : K.S.mg ≤ K.J / (K.Q : ℝ) ^ 60
  low : K.Q ^ 200 * K.ρ ≤ K.S.Rm ∧ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ ≤ K.S.Dm ∧ K.J ≤ K.D₀ ∧ K.lam ≤ K.ρ
  lost : 0 ≤ K.S.lost ∧ (K.Q : ℝ) ^ 20 * K.S.lost ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * (K.ρ * K.D₀) ≤ K.S.η * K.μ
  room : (K.Q : ℝ) ^ 60 * K.μ < K.S.card
  prob : 0 < K.π ∧ (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.lP - K.zX) ≤ K.π
  zs : 1 ≤ K.zX ∧ 0 ≤ K.S.lP ∧ K.zX + K.S.lP ≤ K.J / (K.Q : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 3 * K.zX + 2 * K.x * K.r ≤ K.zW ∧ K.zW ≤ 2 * (K.J / (K.Q : ℝ) ^ 12) ∧ 0 ≤ K.x
  win : ∀ P ∈ K.S.W, K.lam ^ 3 ≤ (P.1 : ℕ) ∧ ((P.1 : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : K.Q ^ 122 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀ ∧ 2 * K.k < K.S.pmin ∧ (K.k : ℝ) ≤ Real.exp K.zX ∧
    curveMargin K.S.c₀ K.k K.ρ₀ K.k ≤ K.J ∧ 20 * (K.ρ : ℝ) ^ 2 * K.J ≤ K.D₀ ∧ (K.ρ : ℝ) ≤ K.J
  slim : K.Q ^ 45 * K.ρ₁ ≤ K.ρ₀ ∧ 1 ≤ K.ρ₁ ∧ (K.Q : ℝ) ^ 30 * K.lam ^ 2 * K.J ≤ K.D₁ ∧ 6 * √(K.ρ₀ : ℝ) ≤ K.er 60
  field : fieldLoss A.F ≤ K.J ∧ (K.r : ℝ) ≤ K.J / K.Q ∧ ∀ I, lh (jetRow K.s ∅ I) ≤ K.J / K.Q
  depth : K.Q ^ 42 ≤ 2 ^ K.j₀ ∧ 2 ^ K.j₀ ≤ 2 * K.Q ^ 42 ∧ K.j₀ ≤ K.Q ^ 2
end Ctx

variable {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
instance {dep : ι → ℕ} : Kind (BlockVariableName dep) := ⟨Prod.snd⟩
structure Shape (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0) : Prop where
  depth_pos_and_le : ∀ l, 0 < dep l ∧ dep l ≤ n
  tau : ∀ l, τ l ≤ 1
  card : Fintype.card (Blk dep) ≤ K.Q

section Rungs
variable (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
abbrev UpperLevelIndex : Type := Blk dep × Fin (K.Q ^ 13 + 1)
abbrev ScaleVariable : Type := UpperLevelIndex K dep ⊕ BlockVariableName dep
instance : Kind (UpperLevelIndex K dep) := ⟨fun _ => false⟩
instance : Kind (ScaleVariable K dep) := ⟨Sum.elim (fun _ => false) Prod.snd⟩
def frV (z : ι → K.C → ℤ) : (BlockVariableName dep × K.C → ℤ) → BlockVariableName dep × K.C → ℤ :=
  shV (fun β : Blk dep => ((β, false) : BlockVariableName dep)) (fun β => (β, true)) fun β => z (G.Blk.l β)
variable {K dep τ}
end Rungs

section Laws
variable (K : Ctx A n) {dep : ι → ℕ} (q : Nat.Primes) (Mx : ι → ℕ) (Λ : A.X q) (F : BlockVariableName dep × K.C → IVar)
def AdmissibleNumerators (c : ℕ) (z : ι → K.C → ℤ) : Prop :=
  ∀ l I, |(z l I : ℝ)| ≤ c * (((q : ℕ) : ℝ) ^ Mx l * Real.exp (K.J / (K.Q : ℝ) ^ 12))
def SmallN (z : ι → K.C → ℤ) : Prop := ∃ y : ι → K.C → ℤ, (∀ l I, |(y l I : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12)) ∧
  z = fun l I => y l I * ((q : ℕ) : ℤ) ^ Mx l
def LipLaw : Prop := Real.log (q : ℕ) * dist Λ Chain.o ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J
def TopLaw : Prop := ∀ (y : A.M.F) (e : ℝ), K.Mid y → 0 ≤ e → K.S.Shaped F y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
  -A.TwistedHeight q Λ y ≤ K.er 10 * K.J * nrm y.ctr + (K.Q : ℝ) ^ 11 * K.lam * K.J * e + K.er 40 * K.J
def GainLaw (zF : BlockVariableName dep → ℝ) : Prop := ∀ (N : ℕ) (s t : Blk dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.IsStandardRepresentative F (K.rows (BlockVariableName dep)) ((N : ℝ≥0) • G.wt dep s t) y (N * K.er 50) 10 (K.Q ^ 10) →
  N * (K.hgt zF (G.wt dep s t) - K.er 9 * K.lam * K.J) ≤ Real.log (q : ℕ) * (A.pl q).b y Λ
def SmallLaw : Prop := ∀ z, SmallN K q Mx z →
  ∃ h : GG, Real.log (q : ℕ) * dist (h • Λ) Λ ≤ K.er 10 * K.J ∧ Off (mvF h F) (app (frV K dep z) F) K.π
end Laws

structure Anchor (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0) where
  q : Nat.Primes
  Λ : A.X q
  F : BlockVariableName dep × K.C → IVar
  zF : BlockVariableName dep → ℝ
  Mx : ι → ℕ
  mv : (ι → K.C → ℤ) → GG
  le : ((q : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  vol : (A.pl q).vol Λ = 0
  conf : IsConfiguration₂ F (K.fl zF) 0
  size : ∀ α, K.Size α.2 (zF α) ∧ K.zX ≤ zF α
  mx : ∀ l, τ l * K.J ≤ Mx l * Real.log (q : ℕ) ∧ Mx l * Real.log (q : ℕ) ≤ 2 * K.J
  mv_zero : mv 0 = 1
  mv_off : ∀ z, AdmissibleNumerators K q Mx 2 z → Off (mvF (mv z) F) (app (frV K dep z) F) K.π
  lip : LipLaw K q Λ
  top : TopLaw K q Λ F
  gain : GainLaw K q Λ F zF
  small : SmallLaw K q Mx Λ F

namespace Anchor
variable {K : Ctx A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : Anchor K dep τ)
abbrev Adm (z : ι → K.C → ℤ) : Prop := AdmissibleNumerators K a.q a.Mx 1 z
def IsAdmissibleAtomAtScale (x : G.Atom dep (ι → K.C → ℤ)) : Prop := a.Adm x.y ∧ AdmissibleWeights x.s x.t
def Ψ (z : ι → K.C → ℤ) (T : A.M.Sub Unit) : ℝ := A.Phi a.q (a.mv z • a.Λ) T
structure Vals where
  x : (Blk dep → ℝ≥0) → (Blk dep → ℝ≥0) → A.M.F
  lev : (Blk dep → ℝ≥0) → (Blk dep → ℝ≥0) → ℝ → ℤ
  fin : ∀ s t, A.Fin' (x s t)
  rep : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.IsSmallCurveLabel (x s t) ∧ K.IsStandardRepresentative a.F (K.rows (BlockVariableName dep)) (G.wt dep s t) (x s t) (K.er 60) 100 1 ∧
    A.D (x s t) ≤ K.hgt a.zF (G.wt dep s t) + K.er 60 * K.lam * K.J ∧ nrm (x s t).ctr ≤ K.Q * K.lam ∧
    A.TwistedHeight a.q a.Λ (x s t) ≤ 2 * K.er 9 * K.lam * K.J
  win : ∀ s t b, b * K.sig ≤ lev s t b ∧ lev s t b ≤ b * K.sig + 2 * K.er 4
  tight : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.er 4 * K.J) ≤ A.Phi a.q a.Λ ((x s t).step (lev s t b))
variable {a}
def Vals.val (V : a.Vals) (x : G.Atom dep (ι → K.C → ℤ)) : A.M.Sub Unit :=
  A.mvS (a.mv x.y) ((V.x x.s x.t).step (V.lev x.s x.t x.β))
end Anchor

end AbcNumberFields.DegreeFree.Layer
