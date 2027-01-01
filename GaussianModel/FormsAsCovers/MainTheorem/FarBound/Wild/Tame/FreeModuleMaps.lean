import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Tame.RingTranslation
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Tame.ApproximateSectionCommutation

noncomputable section

namespace FormsAsCovers.Summit.Far.Tame

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over Matrix Set _root_.FormsAsCovers.Summit.Near
open GaussianFoundations.TestsBoundedBy (spare)
open Submodule (span)
open Free (κ pad vec FreeAmbientModule rows)

local notation "I" => ℕ × ℕ × ℕ

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {n : Deg H → ℕ} {R : Matrices Y.all 𝕋.base.C n}
  {a b h u o : Deg H} {r η ρ : ℝ} {pos : 0 < r} {σ : I → Y.Fn} {U : P → ℝ}

local instance (Q q) : Fintype (pad Y Q q) := (Free.finite_pad ..).fintype

structure Terms (σ : I → Y.Fn) (U : P → ℝ) (g : Deg H) where
  Q : ∀ n, Val (X.E n) → ℝ
  y : I → Y.Fn
  β (q : I) : pad Y Q q → Y.Ring
  near : X.Near U Q
  null : Tendsto (‖y ·‖) tripleUltrafilter (𝓝 0)
  spec (q a) : β q a ∈ Y.all.sec g ∧ Lies (range TestsBoundedBy.odd) (β q a) ∧ od (y q) ∣ od (σ q) * od a.1 - Y.fn (β q a)

variable (R pos h u o) in
structure Maps (𝒞 : Set (Deg H)) (η : ℝ) where
  t : Seed R h pos
  σ : I → Y.Fn
  φ (c : Deg H) : rows 𝕋.base pos ↑(c + u) →ₗ[𝕋.base.flat.Cᵐᵒᵖ] Fin (n (c + o)) → 𝕋.base.flat.C
  mem {c : Deg H} : c ∈ 𝒞 → ∀ v, (v.1, φ c v) ∈ t.rel σ (c + o)
  large : ∃ w : Fin (n (0 + o)) → _, Mx.rk (R.act (0 + o) (0 + o) 1) - η ≤ extent w ∧ ∀ j, ∃ v ∈ rows 𝕋.base pos ↑(0 + u), (v, w j) ∈ t.rel σ (0 + o)

end FormsAsCovers.Summit.Far.Tame
