import ZilberPink.Siegel.AxSchanuel.Statements.Part06
set_option autoImplicit false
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
abbrev SI (g : Geo) := g.κ
abbrev Sp (g : Geo) := g.Γ
abbrev Vg (g : Geo) := SI g → ℂ
variable {g : Geo}
open Classical in
def actV (γ : Sp g) (v : Vg g) : Vg g := if v ∈ g.X then g.a γ v else v
def ok (_ : Sp g) (v : Vg g) : Prop := v ∈ g.X
structure Unif (g : Geo) (m : Type) [Fintype m] where
  Γ : Subgroup (Sp g)
  Ω : Set (Vg g)
  x : Vg g → m → ℂ
  isOpen : IsOpen Ω
  dne : ∀ γ ∈ Γ, ∀ v ∈ Ω, ok γ v
  stable : ∀ γ ∈ Γ, ∀ v ∈ Ω, actV γ v ∈ Ω ∧ x (actV γ v) = x v
  an : AnalyticOnNhd ℂ x Ω
  imm : ∀ v ∈ Ω, ∃ f : SI g → m, Function.Injective (fderiv ℂ (fun y p => x y (f p)) v)
  proper : ∀ K : Set (m → ℂ), IsCompact K → ∃ K' ⊆ Ω, IsCompact K' ∧
    ∀ v ∈ Ω, x v ∈ K → ∃ γ ∈ Γ, actV γ v ∈ K'
end ShimuraZilberPink.As
