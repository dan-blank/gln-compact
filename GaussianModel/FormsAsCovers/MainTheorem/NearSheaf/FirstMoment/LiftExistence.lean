import GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FirstMoment.Cone
import GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FirstMoment.LiftedNorm
import GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.AmpleDegree

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Near

open Grand Grand.Limit Filter Topology Finset NumberField Second
open FormsAsCovers.Graph (IsGauss)
open FormsAsCovers.Near.Lift (convolve)
open Fibres (polars polars_mem hilbertTest)
open Exact (IsBase place moved point)

variable {Q I : Type} [Divisors Q] [Fintype I] [DecidableEq I] {n d : ℕ} {M : Summit.Model Q d}

variable [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)]

omit [IsGauss (Fld n)] in
theorem suite_hasNorm [NeZero d] {P J : Type} [Divisors P] {pr : P → Graph.Pair n} {N k ε V F o κ} [NeZero N] {A : Exact.TubeFamily N (moved k pr) ε} (S : Exact.Suite (J := J) A V F o κ)
    (le : Exact.modelConstantsCost d ≤ κ) {σ : Q → P × ℝ} (s : Exact.Pulls σ) (a) : letI τ q := Prod.map (place k 0) id (σ q)
    ∀ᶠ H in Exact.polarisations Q, ∃ γ : Deg H, 0 ≤ γ.1 ∧ ∀ ⦃h : (convex Q).Convex⦄ (e : Deg h = Deg H), ∀ R ≥ (1 : ℝ), IsConvex (R • h.1 - S.H ∘ τ) → ∀ N ≥ (1 : ℝ),
      IsConvex (h.1 - N • S.Z ∘ τ) → ∀ c : ℝ, |c| * (S.B * R ^ (frank n - 1 + 1) / N) ≤ slack d → ∀ {X : Summit.Model Q d} (Y : X.Over), HasNorm Y (Submodule.inclusion e.ge γ)
        (regradedTest e (c • hilbertTest H d ((S.ζ a).pull (τ · |>.1)) (point (V ∘ Prod.fst) Prod.snd ∘ τ))) (slack d) :=
  eventually_hasNorm (S.exact a) le (fun _ c => s ((Exact.pulls_place 0).map c)) S.convex (S.dominates _ (.inl rfl)).convex

end FormsAsCovers.Summit.Near
