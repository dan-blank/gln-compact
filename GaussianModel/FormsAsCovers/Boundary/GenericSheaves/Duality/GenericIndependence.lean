import GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Duality.PlacesExist
import GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Cuts.Basic
import GaussianModel.FormsAsCovers.Boundary.GenericSheaves.ModelAlgebras

noncomputable section

namespace FormsAsCovers.Boundary.Long.Mirror

open Grand Grand.Limit NumberField Filter FormsAsCovers.Tests FormsAsCovers.Tests.Global Metric
open _root_.FormsAsCovers.Graph (graph band)
open FormsAsCovers.Tests.Cusp (IsTame weight)

variable {P : Type} {r n₀ : ℕ} [NeZero r]

section
variable {Y : Space P} {W : Ground P} {B : P → ℝ} {t t' t'' : ∀ T : Sheaves P, (T.Ob → ℝ) → T.Ob → ℝ}

variable (Y W r n₀ t t') in
def Alike : Prop := ∀ᶠ M in models r n₀ Y, ∀ v X, W.Generic (M.T v) X → M.test t v X = M.test t' v X

theorem Alike.symm (h : Alike r n₀ Y W t t') : Alike r n₀ Y W t' t := h.mono fun _ e v X g => (e v X g).symm

theorem Alike.trans (h : Alike r n₀ Y W t t') (k : Alike r n₀ Y W t' t'') : Alike r n₀ Y W t t'' := (h.and k).mono fun _ e v X g => (e.1 v X g).trans (e.2 v X g)

theorem Alike.le (h : Alike r n₀ Y W t t') : ∀ᶠ M in models r n₀ Y, ∀ D a, (W.norms M.T).le D (M.test t') a → (W.norms M.T).le D (M.test t) a :=
  h.mono fun _ e _ _ => Exists.imp fun _ l v X m g => e v X g ▸ l v X m g

end

variable {n m N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [HasField m] [Graph.RankOne m] [IsPrincipalIdealRing (𝓞 (Fld m))] [Divisors P] [NeZero m]
  [Graph.IsGauss (Fld m)] {S : Set P} {c : P → Chain n} {d : P → Chain m} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {σ : ℝ} {χ : ℝ → ℂ} {ψ ψ' : ℝ → ℝ} {W : Ground S}

variable (W c) in
structure HasLegs : Prop where
  band : W.τ ∈ (space S).Div
  div (j) : W.z j ∈ (space S).Div
  le {u} : Small (fun p : S => c p) u → ∃ j, u ≤ W.z j

variable (h : IsSharp S c d) (K : Charts S c (fun p => graph (d p)) N) (tame : IsTame N φ) (l : LocallyLipschitz χ) (s : χ.support ⊆ closedBall σ (1 / 4)) (b : IsShort σ ψ)
include h tame l s b

end FormsAsCovers.Boundary.Long.Mirror
