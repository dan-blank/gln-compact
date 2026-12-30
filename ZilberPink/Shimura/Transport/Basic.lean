import ZilberPink.Siegel.AxSchanuel.Statements.Part06
import ZilberPink.UniversalFamily.CoversAndMonodromy.Covers
set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.As
open Matrix Complex Filter Topology Metric SiegelZilberPink.AxSchanuelOnArc HypothesesPart1.AS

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
abbrev Fib (g : Geo) (e : Type) := Vg g × (e → ℂ)
abbrev Tot (g : Geo) (d e : Type) := (d → ℂ) × Fib g e
def actF {e : Type} (γ : Sp g) (q : Fib g e) : Fib g e := (actV γ q.1, q.2)
section
variable {G : Geo} {m d e : Type} [Fintype m] [Fintype d] [Fintype e]
structure IsCov (h : MvPolynomial d ℂ) (S : Set (Tot g d e)) (Γ : Subgroup (Sp g)) : Prop where
  ne : h ≠ 0
  mem : ∀ p ∈ S, MvPolynomial.eval p.1 h ≠ 0 ∧ ∀ γ ∈ Γ, ok γ p.2.1
  stable : ∀ γ ∈ Γ, ∀ p ∈ S, (p.1, actF γ p.2) ∈ S
  loc : ∀ w0, MvPolynomial.eval w0 h ≠ 0 → ∃ r > 0, ∃ 𝓑 : Set ((d → ℂ) → Fib g e), 𝓑.Finite ∧
    (∀ σ ∈ 𝓑, AnalyticOnNhd ℂ σ (Metric.ball w0 r) ∧ ∀ w ∈ Metric.ball w0 r, (w, σ w) ∈ S) ∧
    ∀ p ∈ S, p.1 ∈ Metric.ball w0 r → ∃ γ ∈ Γ, ∃ σ ∈ 𝓑, p.2 = actF γ (σ p.1)
  inj : ∀ p ∈ S, ∃ W ∈ 𝓝 p, Set.InjOn Prod.fst (S ∩ W)
end
structure Lift {G : Geo} {d e : Type} [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (Tot G d e))
    (β : ℂ → Tot G d e) : Prop where
  an : AnalyticOnNhd ℂ β UpperHalfPlaneSet₃
  mem : ∀ u ∈ UpperHalfPlaneSet₃, β u ∈ S
  tame : ∃ C : ℝ, ∀ u ∈ UpperHalfPlaneSet₃, ‖(β u).1‖ ≤ C * Real.exp (C * u.im) ∧
    ‖MvPolynomial.eval (β u).1 h‖⁻¹ ≤ C * Real.exp (C * u.im)
section
variable {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : Unif g m} {v1 : Vg g}
def Conn.G (C : Conn U v1) (v : Vg g) : Mat g ℂ := (C.μ v)⁻¹ • C.Gt v
structure Root (C : Conn U v1) (α : ℂ → Vg g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) where
  Δ : Set ℂ
  D : Set (d1 ⊕ d2 → ℂ)
  Q : SeparableEquationSystem (d1 ⊕ d2) (m ⊕ NN g × NN g)
  σ : (d1 ⊕ d2 → ℂ) → Vg g
  ξ : (d1 ⊕ d2 → ℂ) → m → ℂ
  gm : (d1 ⊕ d2 → ℂ) → Mat g ℂ
  arc : ArcIn a Δ D
  sub : Δ ⊆ ball 0 ρ
  mov : ∀ u ∈ Δ, ∃ i, deriv (fun t => a t (.inl i)) u ≠ 0
  anσ : AnalyticOnNhd ℂ σ D
  anξ : AnalyticOnNhd ℂ ξ D
  ang : MatrixAnalyticOnNhd ℂ gm D
  nashσ : ∀ p, Nash D fun w => σ w p
  eqs : ∀ w ∈ D, MvPolynomial.eval w Q.h ≠ 0 ∧
    ∀ j, evP (Q.P j) w (Sum.elim (ξ w) (fun e : NN g × NN g => gm w e.1 e.2) j) = 0
  val : ∀ u ∈ Δ, σ (a u) = α u ∧ ξ (a u) = U.x (α u) ∧ gm (a u) = C.G (α u)
structure Chart (C : Conn U v1) (α : ℂ → Vg g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) extends Root C α ρ a where
  s : (d1 ⊕ d2 → ℂ) → Vg g
  ans : AnalyticOnNhd ℂ s D
  mems : ∀ w ∈ D, s w ∈ C.W ∧ (gm w).det ≠ 0 ∧ ∀ p, U.x (s w) (C.f p) = ξ w (C.f p)
  vals : ∀ u ∈ Δ, s (a u) = α u
def Chart.c {C : Conn U v1} {α : ℂ → Vg g} {ρ : ℝ} {a : ℂ → d1 ⊕ d2 → ℂ} (X : Chart C α ρ a)
    (w : d1 ⊕ d2 → ℂ) : Mat g ℂ := X.gm w * (C.G (X.s w))⁻¹
end
end ShimuraZilberPink.As
