import AbelianVarieties.MumfordTate.TateForms.GroupTheory.NilpotentLattices.Defs

open Matrix Topology Filter Metric PowerSeries
open scoped Pointwise ContDiff

noncomputable section
namespace MumfordTateTateForms.V

structure Surf (G Y : Type) [Group G] [TopologicalSpace Y] [MulAction G Y] (n : ℕ) where
  t2 : T2Space Y
  conn : ConnectedSpace Y
  cont : ContinuousConstSMul G Y
  proper : ProperlyDiscontinuousSMul G Y
  cocpt : ∃ K : Set Y, IsCompact K ∧ ∀ y : Y, ∃ g : G, g • y ∈ K
  ch : Y → OpenPartialHomeomorph ℂ Y
  zero_mem : ∀ y, 0 ∈ (ch y).source
  ch_zero : ∀ y, ch y 0 = y
  trans : ∀ y y' w, w ∈ (ch y).source → ch y w ∈ (ch y').target →
    AnalyticAt ℂ (fun w => (ch y').symm (ch y w)) w
  smul_chart : ∀ (g : G) y, ∀ᶠ w in 𝓝 (0 : ℂ), ch (g • y) w = g • ch y w
  disj : ∀ y (g : G), ∀ p ∈ (ch y).target, g • p ∈ (ch y).target → g = 1
  X : Fin (n + 2) → Y → ℂ
  X_inv : ∀ a (g : G) y, X a (g • y) = X a y
  free : ∀ y, X 0 y ≠ 0 ∨ X 1 y ≠ 0
  X_open : ∀ a, IsOpen {y | X a y ≠ 0}
  X_hol : ∀ a b y, X a y ≠ 0 → AnalyticAt ℂ (fun w => X b (ch y w) / X a (ch y w)) 0
  x : Y
  x_zero : X 0 x ≠ 0
  param : ∀ᶠ w in 𝓝 (0 : ℂ), X 1 (ch x w) / X 0 (ch x w) = w

def tay (φ : ℂ → ℂ) : PowerSeries ℂ := PowerSeries.mk fun j => iteratedDeriv j φ 0 / j.factorial
def tr {G Y : Type} [SMul G Y] (g : G) (f : Y → ℂ) : Y → ℂ := fun y => f (g • y)
def Rad (ρ : ℝ) (p : PowerSeries ℂ) : Prop := ∃ φ, AnalyticOnNhd ℂ φ (ball 0 ρ) ∧ tay φ = p
namespace Surf
variable {G Y : Type} [Group G] [TopologicalSpace Y] [MulAction G Y] {n : ℕ} (S : Surf G Y n)

def HolAt (d : ℕ) (f : Y → ℂ) (y : Y) : Prop :=
  ∀ a, S.X a y ≠ 0 → AnalyticAt ℂ (fun w => f (S.ch y w) / S.X a (S.ch y w) ^ d) 0
def E (Γ : Subgroup G) (d : ℕ) : Submodule ℂ (Y → ℂ) where
  carrier := {f | (∀ y, S.HolAt d f y) ∧ ∀ g ∈ Γ, tr g f = f}
  add_mem' := by
    rintro f f' ⟨h, k⟩ ⟨h', k'⟩
    refine ⟨fun y a ha => ?_, fun g hg => ?_⟩
    · simp only [Pi.add_apply, add_div]
      exact (h y a ha).add (h' y a ha)
    · funext y
      exact congrArg₂ (· + ·) (congrFun (k g hg) y) (congrFun (k' g hg) y)
  zero_mem' := ⟨fun y a _ => by simpa using analyticAt_const, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c f ⟨h, k⟩
    refine ⟨fun y a ha => ?_, fun g hg => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, mul_div_assoc]
      exact analyticAt_const.mul (h y a ha)
    · funext y
      exact congrArg (c * ·) (congrFun (k g hg) y)
def nX (y : Y) : ℝ := √(‖S.X 0 y‖ ^ 2 + ‖S.X 1 y‖ ^ 2)
def nrm (d : ℕ) (f : Y → ℂ) (y : Y) : ℝ := ‖f y‖ / S.nX y ^ d
def ex (d : ℕ) (f : Y → ℂ) : PowerSeries ℂ := tay fun w => f (S.ch S.x w) / S.X 0 (S.ch S.x w) ^ d
structure Peak where
  ι : Type
  [fin : Fintype ι]
  c : ι → Y
  r₁ : ι → ℝ
  r₂ : ι → ℝ
  r₃ : ι → ℝ
  lt : ∀ i, 0 < r₁ i ∧ r₁ i < r₂ i ∧ r₂ i < r₃ i
  sub : ∀ i, closedBall 0 (r₃ i) ⊆ (S.ch (c i)).source
  cover : ∀ y : Y, ∃ (i : ι) (g : G), ∃ w ∈ ball (0 : ℂ) (r₁ i), y = g • S.ch (c i) w
  s : ι → Y → ℂ
  s_mem : ∀ i, s i ∈ S.E ⊤ 1
  a : ι → ℝ
  θ : ℝ
  θ_lt : 0 < θ ∧ θ < 1
  le_one : ∀ i y, S.nrm 1 (s i) y ≤ 1
  half : ∀ i, 1 / 2 ≤ a i ∧ ∀ w ∈ closedBall (0 : ℂ) (r₃ i), 1 / 2 ≤ S.nrm 1 (s i) (S.ch (c i) w)
  inner : ∀ i, ∀ w ∈ ball (0 : ℂ) (r₁ i), a i ≤ S.nrm 1 (s i) (S.ch (c i) w)
  outer : ∀ i w, r₂ i ≤ ‖w‖ → ‖w‖ ≤ r₃ i → S.nrm 1 (s i) (S.ch (c i) w) ≤ θ * a i
  Ct : ℝ
  chg : ∀ i j (g : G), ∀ w ∈ closedBall (0 : ℂ) (r₃ i),
    g • S.ch (c i) w ∈ S.ch (c j) '' closedBall 0 (r₃ j) →
    ‖deriv (fun w => (S.ch (c j)).symm (g • S.ch (c i) w)) w‖ ≤ Ct
attribute [instance] Peak.fin

variable {S}
end Surf

end MumfordTateTateForms.V
