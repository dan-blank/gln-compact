import ZilberPink.Shimura.Transport.Basic
import ZilberPink.Shimura.Analysis.Statements
import ZilberPink.Shimura.LieTheory.Statements
import ZilberPink.UniversalFamily.Statement
set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.As
open Matrix Complex Filter Topology Metric SiegelZilberPink.AxSchanuelOnArc
open ShimuraZilberPink.Analysis₂ (zc)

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
end ShimuraZilberPink.As
