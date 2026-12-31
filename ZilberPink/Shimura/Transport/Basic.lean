import ZilberPink.Siegel.AxSchanuel.Statements.Part06
noncomputable section
namespace ShimuraZilberPink.As
open Matrix Complex Filter Topology Metric SiegelZilberPink.AxSchanuelOnArc

structure Geo where
  κ : Type
  n : Type
  Γ : Type
  [fκ : Fintype κ]
  [dκ : DecidableEq κ]
  [fn : Fintype n]
  [dn : DecidableEq n]
  [gr : Group Γ]
  X : Set (κ → ℂ)
  a : Γ → (κ → ℂ) → κ → ℂ
  ρ : Γ →* Matrix n n ℤ
  Tp : Matrix n n (MvPolynomial κ ℂ)
  Tm : Matrix n n (MvPolynomial κ ℂ)
  E : Matrix n n ℂ
  op : IsOpen X
  law : ∀ v ∈ X, a 1 v = v ∧ ∀ γ, a γ v ∈ X ∧ AnalyticAt ℂ (a γ) v ∧ ∀ δ, a (δ * γ) v = a δ (a γ v)
  inv : Tm * Tp = 1 ∧ E * E = E
attribute [instance] Geo.fκ Geo.dκ Geo.fn Geo.dn Geo.gr
variable {g : Geo}
end ShimuraZilberPink.As
