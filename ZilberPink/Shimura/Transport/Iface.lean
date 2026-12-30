import ZilberPink.Shimura.Transport.Basic
import ZilberPink.Shimura.Analysis.Statements
import ZilberPink.Shimura.LieTheory.Statements
import ZilberPink.UniversalFamily.CoversAndMonodromy.Connectedness
set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.As
open Matrix Complex Filter Topology Metric SiegelZilberPink.AxSchanuelOnArc HypothesesPart1.AS
open ShimuraZilberPink.Analysis₂ (zc)

structure Hod (g : Geo) (p : Type) [Fintype p] [DecidableEq p] where
  ρ : Sp g →* Matrix p p ℤ
  K : Vg g → Matrix p p ℝ
  H : Vg g → Matrix p p ℝ
  an : MatrixAnalyticOnNhd ℝ K g.X ∧ MatrixAnalyticOnNhd ℝ H g.X
  pos : ∀ v ∈ g.X, (H v).PosDef ∧ ∀ w, entrywiseDirectionalDeriv ℝ H v w = H v * entrywiseDirectionalDeriv ℝ K v (I • w)
  inv : ∀ γ, ∀ v ∈ g.X, (zr (ρ γ))ᵀ * H (actV γ v) * zr (ρ γ) = H v
  grow : ∀ β, AnalyticOnNhd ℂ β UpperHalfPlaneSet₃ → Set.MapsTo β UpperHalfPlaneSet₃ g.X → ∃ (C : ℝ) (c : ℕ), ∀ u ∈ UpperHalfPlaneSet₃, ∀ i j,
    |H (β u) i j| ≤ C * kap u ^ c ∧ |(H (β u))⁻¹ i j| ≤ C * kap u ^ c
structure Cht (D : LieLatticeDatum) where
  N : ℕ
  B : Matrix (Fin D.n) (Fin N) ℂ
  Ω : Set (Fin N → ℂ)
  pt : (Fin N → ℂ) → CoordVector D.n ℝ
  cd : CoordVector D.n ℝ → Fin N → ℂ
  op : IsOpen Ω ∧ Convex ℝ Ω ∧ Bornology.IsBounded Ω ∧ Function.Injective B.mulVec ∧ D.pm D.y₀ * B = B
  bij : (∀ v ∈ Ω, pt v ∈ D.X ∧ cd (pt v) = v) ∧ ∀ y ∈ D.X, cd y ∈ Ω ∧ pt (cd y) = y ∧ B *ᵥ cd y = D.co D.y₀ y
  an : AnalyticOnNhd ℝ pt Ω ∧ ContinuousOn cd D.X
  cr : ∀ v ∈ Ω, ∀ w, fderiv ℝ pt v (I • w) = -(ad D.L ℝ (pt v) *ᵥ fderiv ℝ pt v w)
  hol : ∀ γ, IsAut D.L D.y₀ γ → AnalyticOnNhd ℂ (fun v => cd (act γ (pt v))) Ω
def KEY : Prop := ∀ (g : Geo) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (Tot g d e)) Γ,
  IsCov h S Γ → IsConnected S → ∀ (p : Type) [Fintype p] [DecidableEq p] (R : Hod g p) (Λ : Submodule ℤ (p → ℤ)),
    (∀ γ ∈ Γ, ∀ b ∈ Λ, R.ρ γ *ᵥ b ∈ Λ) → ∀ q ∈ S, ∀ q' ∈ S, ∀ b ∈ Λ, (R.K q.2.1 - R.K q'.2.1) *ᵥ (fun i => (b i : ℝ)) ∈
      Submodule.span ℝ ((fun (b : p → ℤ) i => (b i : ℝ)) '' (Λ : Set (p → ℤ)))
end ShimuraZilberPink.As
