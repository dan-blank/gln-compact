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
abbrev NN (g : Geo) := g.n
abbrev Sp (g : Geo) := g.Γ
abbrev Vg (g : Geo) := SI g → ℂ
abbrev Mat (g : Geo) (R : Type) := Matrix (NN g) (NN g) R
variable {g : Geo}
open Classical in
def actV (γ : Sp g) (v : Vg g) : Vg g := if v ∈ g.X then g.a γ v else v
def ok (_ : Sp g) (v : Vg g) : Prop := v ∈ g.X
def spR (R : Type) [CommRing R] (γ : Sp g) : Mat g R := (g.ρ γ).map (Int.cast : ℤ → R)
def Flag (v : Vg g) (y : Mat g ℂ) : Prop := (1 - g.E) * g.Tm.map (MvPolynomial.eval v) * y * g.E = 0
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
structure Conn {m : Type} [Fintype m] (U : Unif g m) (v1 : Vg g) where
  Gt : Vg g → Mat g ℂ
  μ : Vg g → ℂ
  f : SI g → m
  W : Set (Vg g)
  B : SI g → Vg g → Mat g ℂ
  anG : MatrixAnalyticOnNhd ℂ Gt U.Ω
  equi : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∃ κ : ℂ, κ ≠ 0 ∧ Gt (actV γ v) = κ • (spR ℂ γ * Gt v)
  flag : ∀ v ∈ U.Ω, Flag v (Gt v)
  isOpen : IsOpen W
  mem : v1 ∈ W
  sub : W ⊆ U.Ω
  chart : ∀ v ∈ W, Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v)
  anμ : AnalyticOnNhd ℂ μ W
  ne : ∀ v ∈ W, μ v ≠ 0 ∧ (Gt v).det ≠ 0
  anB : ∀ k, MatrixAnalyticOnNhd ℂ (B k) W
  conn : ∀ v ∈ W, ∀ w, entrywiseDirectionalDeriv ℂ (fun y => (μ y)⁻¹ • Gt y) v w =
    ((μ v)⁻¹ • Gt v) * ∑ k, fderiv ℂ (fun y => U.x y (f k)) v w • B k v
  algx : ∀ j, AlgOn W (fun v p => U.x v (f p)) (fun v => U.x v j)
  algB : ∀ k i j, AlgOn W (fun v p => U.x v (f p)) (fun v => B k v i j)
section
variable {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : Unif g m} {v1 : Vg g}
def Conn.G (C : Conn U v1) (v : Vg g) : Mat g ℂ := (C.μ v)⁻¹ • C.Gt v
end
end ShimuraZilberPink.As
