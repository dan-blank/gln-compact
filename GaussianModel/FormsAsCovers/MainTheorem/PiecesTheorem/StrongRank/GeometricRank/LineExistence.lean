import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.SmallEquations
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.NormBounds
import GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.ProfileTests

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open Filter Topology Transport RamanujanBound NumberField Robustness.Link
open Grand.Limit (Divisors IsConvex majorant)
open Fibres (polars sharp)
open Products.Rough (shift)
open Robustness.ExactTestTheory (eventually_sloped)

variable {P P₀ : Type} [Divisors P] [Divisors P₀] {d d₀ : ℕ} [NeZero d] {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {A H : (convex P).Convex}

local instance instNonempty_gaussianModel_1 : Nonempty P := Divisors.nonempty P

structure Line (N k : ℕ) (z W : Deg H) (t : Generic.Test (X.self.all.axes H)) (Ω : Set P) (𝓦 : Set (P → ℝ)) (n : ℕ → ℕ) (h : ℕ → Deg H) (K ε a l₀ l₁ : ℝ) where
  {H' : (convex (P × ℝ)).Convex}
  w : Walls X H' W
  (points p : ℕ → Deg H')
  τ : ℕ → Test H'
  linePolarisation (i) : StrongRankDescent.SmallSlopeLinePolarisation (h i) (p i) N ε
  width (i) : width (linePolarisation i).L (slopes (points i)) = (3 * N : ℝ)⁻¹
  large : ∃ δ > (0 : ℝ), ∀ i, δ • H'.1 ≤ (p i).1
  covers : ∀ x ∈ Ω, W.1 x ≤ w.B.1 x
  rig ⦃e g : ℕ → Deg H⦄ : (∀ i, (IsConvex (e i).1 ∧ 0 ≤ (e i).1) ∧ Dom (X.self.all.rich H) (K • (h i + e i)) (g i)) → letI q i := p i + w.up (e i); letI σ i := τ i ∘ₗ shift (w.up (g i))
    Rig N k z t w n points (h + e) g q σ l₀ l₁ ∧ Deep X.line atTop (H := fun _ => H') σ (fun i => {(n i • w.K).1}) q a ∧ ∀ ⦃u : Deg H⦄, u.1 ∈ 𝓦 → (∀ᶠ i in atTop, IsConvex ((h i + e i).1 - a • u.1)) →
      (∀ᶠ i in atTop, AreSmall X.line.self {(w.up u).1} ((N : ℝ)⁻¹ • q i)) ∧ Deep X.line atTop (H := fun _ => H') σ (fun i => {(w.up u).1, (n i • w.K).1}) q ε

variable {m M : ℕ} [Grand.HasField m] [IsPrincipalIdealRing (𝓞 (Grand.Fld m))] [NeZero M] [NeZero m] {pr : P → Graph.Pair m} {F : Tests.Global.Lattices m M → ℝ} {σ : ℝ} {B : P → ℝ}
  {ξ : Tests.Poly P} {π : P → P₀} {V z : P₀ → ℝ} {Q : ℕ → P₀ → ℝ} {𝒞 : Cone P}

variable (X X₀ pr F σ π V z Q 𝒞) in
structure Factor where
  hom : X₀.Hom X (· ∘ π)
  ζ : Summit.Exact.Class P₀
  r : ℝ
  Z : P₀ × ℝ → ℝ
  pos : 0 < r
  nef : IsConvex Z ∧ IsConvex (-V) ∧ IsConvex z
  nonneg : 0 ≤ z
  polytope (j) : IsConvex (Q j)
  bounds : Bounds X₀.line (fun H => r⁻¹ • lineTest d₀ ζ V r H) Q Z fun i => strict (V - (i : ℝ) • z) r
  vars : ∀ᶠ H in polars _, ∀ j, ∀ u ∈ ((ζ.pull Prod.fst).poly (Summit.Exact.point (V ∘ Prod.fst) (r * ·.2 : P₀ × ℝ → ℝ)) j).vars, u ∈ Deg H
  units : Tests.Flat.IsUnits fun p => (pr p).chain
  ext : Fibres.Extends pr (V ∘ π) (ζ.pull π) F σ
  fading : Generic.HasNarrowDenominators X (z ∘ π) (sharp pr)
  finite : (sharp pr).Nonempty ∧ ∀ p ∈ sharp pr, z (π p) = 0
  base : (fun p => Z (π p, 0)) ∈ 𝒞.1 ∧ -V ∘ π ∈ 𝒞.1 ∧ z ∘ π ∈ 𝒞.1

theorem convex_strict (c : IsConvex (-V)) (r) : IsConvex (-strict V r) :=
  ((convex_fst c).add (Divisors.sup_mem (convex_snd r) IsConvex.zero)).congr fun _ => by simp [strict]; ring

theorem twisted_shift (n ξ) (a b : Deg H) (t) : twisted n ξ a t ∘ₗ shift b = twisted n ξ (a + b) t := LinearMap.ext fun F => congrArg (t <| Fibres.derive H n ξ ·) (shift_shift a b F)

end FormsAsCovers.Summit.Prime.Strong
