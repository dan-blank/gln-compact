import GaussianModel.FormsAsCovers.MainTheorem.Boundary.GoodPrimeVanishing

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Boundary
open Filter Topology Fibres FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Sheaves NumberField
open Grand (HasField Fld Exponent)
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Graph (Pair IsGauss)
open FormsAsCovers.Tests.Space (sup_div mem_div)
open Period.Local (euler)
open FormsAsCovers.Near.Copy (whole)

variable {P : Type} [Divisors P] {d e : ℕ} [NeZero d] {X : Summit.Model P d} {B : (convex P).Convex} {Z G D u : P → ℝ} {L : List (P → ℝ)} {R : ℝ} {Φ Θ : Operator P}

variable (X) in
theorem polars_nef (c : IsConvex G) : ∀ᶠ H in polars P, ∃ R ≥ (1 : ℝ), ∀ Y : X.Over, R • (theory H Y).H - G ∈ (theory H Y).Nef := by
  filter_upwards [polars_mem (mem_div (Y := convex P) c)] with H m
  obtain ⟨R, one, -, nef⟩ := (theory H X.self).exists_dom ((div_theory H X.self).ge m)
  exact ⟨R, one, fun _ => nef⟩

variable (X Z Θ) in
def IsBounded : Prop := ∀ᶠ H in polars P, ∃ a, ∀ Y : X.Over, (theory H Y).IsTest ((theory H Y).LiesOn Z) a (Θ _ euler)

variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] {pr : P → Pair n} (special : IsSpecial Z N pr)
include special

theorem IsBounded.test (h : IsBounded X Z Θ) {f : Lattices n N → ℝ} {σ} (w : IsShort f σ) : IsBounded X Z fun T χ => Fibres.test pr T f Z (Θ T χ) := by
  obtain ⟨G, c, e, a, k⟩ := exists_bounded d special w
  filter_upwards [h, polars_nef X c, Hecke.polars_true X k] with H ⟨b, t⟩ ⟨R, one, nef⟩ k
  exact ⟨_, fun Y => let ⟨s, x, y⟩ := k Y R one (nef Y) (t Y)
    ⟨fun _ _ _ e a b c => by simpa only [y _ a a, y _ b b, y _ c c] using x.1 e a b c, x.2, fun m => (congrArg abs (y _ m m)).trans_le (x.le m)⟩⟩

omit special in
variable (X B u pr) in
def IsToric : Prop := ∀ δ > (0 : ℝ), ∃ (k : ℕ) (φ : Fin k → Exponent n), ∃ v ∈ (convex P).Div, 0 ≤ v ∧ X.Negligible B v ∧
  ∀ p, u p ≤ ∑ i, |(pr p).chain.val (φ i)| + v p + δ * X.weak p

variable [IsGauss (Fld n)] {b : ℝ} {f : ℤ → Lattices n N → ℝ} {g : Polynomial ℝ}

end FormsAsCovers.Summit.Boundary
