import GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.Defs
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.FieldTestObjects

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open CategoryTheory QuaternionForms RamanujanBound Transport Filter Topology Set
open Grand.Limit (Divisors IsConvex)
open Transport.Frame (rowsOf irreg IsSharp)

variable {P P₀ ι : Type} [Divisors P] [Divisors P₀] {d d₀ : ℕ} {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {pull : (P₀ → ℝ) → P → ℝ} (f : X₀.Hom X pull)

variable (X pull) in
structure Level (U : P → ℝ) where
  H : (Summit.convex P).Convex
  (Q Z : Deg H)
  z : (Summit.convex P₀).Convex
  D : Set (P → ℝ)
  fixed : Q.1 = U
  base : Z.1 = pull z
  nef : IsConvex U
  big : X.IsBig H
  ample : IsAmple (X.self.all.rich H) (Q + Z)

variable {U : P → ℝ}

abbrev Level.p (L : Level X pull U) : Deg L.H := L.Q + L.Z

abbrev Level.row (L : Level X pull U) (a : ℝ × ℝ) : Deg L.H := a.1 • L.Q + a.2 • L.Z

variable (l : Filter ι) (L : ι → Level X pull U) {Y : ι → X.Over} (w η : ℝ)

structure Akin (M : ∀ i, Bool → (Y i).Mod (L i).H) (R : ∀ i a, Submodule (Y i).Cᵐᵒᵖ ((Covers.total (M i)).obj a)) : Prop where
  graph : ∀ᶠ i in l, ∀ t ∈ Icc (-w) w, ∀ k, Exact.projectionDefect (V := fun k => (M i k).obj (t • (L i).p)) Rk k (R i (t • (L i).p)) ≤ .ofReal η
  const : ∀ᶠ i in l, ∀ a c, R i a ≤ (R i a).comap (Model.Over.mul (Covers.total (M i)) a a ((Y i).const c)).hom
  base : ∀ᶠ i in l, ∀ ⦃a b : ℝ × ℝ⦄ ⦃e⦄, (-w, -w) ≤ a → b ≤ (w, w) → 0 ≤ e → a.1 < b.1 → a.2 + e < b.2 → ∀ δ > 0, ∃ θ > 0,
    ∀ᶠ s in (X₀.self.nearby (e • (L i).z.1)).comap X₀.self.embed, Covers.Respects (L i).p (R i) θ δ ((L i).row a) ((L i).row b) (f.change.hom s)
  letters ⦃a b : ℝ × ℝ⦄ ⦃e : ℝ⦄ : (-w, -w) ≤ a → b ≤ (w, w) → 0 ≤ e → a.1 + e < b.1 → a.2 < b.2 → ∀ δ > 0, ∃ θ > 0,
    ∀ᶠ s in (X.self.nearby (e • U)).comap X.self.embed, ∀ᶠ i in l, Covers.Respects (L i).p (R i) θ δ ((L i).row a) ((L i).row b) s

structure IsRough (E : ∀ i, (Y i).Cx (L i).H) : Prop where
  deep : Hodge.HasDeepSizeBound l (L · |>.p) E
  has : ∀ᶠ i in l, (Values.kind (Y i) (L i).H (L i).D).Has (L i).p (E i)
  regular : ∀ᶠ i in l, ∀ g, Dom ((Y i).all.rich (L i).H) (w • (L i).p) g → irreg (E i) g ≤ η

def IsSmooth (E : ∀ i, (Y i).Cx (L i).H) : Prop := ∀ ε > 0, IsRough l L w ε E ∧ ∀ᶠ i in l, ∃ (M : (Y i).Mod (L i).H) (u : M ⟶ rowsOf (E i)), Model.Over.IsPlain M ∧
  ∀ g, Dom ((Y i).all.rich (L i).H) (w • (L i).p) g → Exact.off Rk (u.app g).hom ≤ .ofReal ε

def Decides (t : ∀ i, Test (L i).H) (K ε : ℝ) : Prop := ∀ ⦃κ : Type⦄ ⦃l' : Filter κ⦄ ⦃s⦄, Tendsto s l' l → ∀ ⦃Y : κ → X.Over⦄ ⦃E : ∀ j, Bool → (Y j).Cx (L (s j)).H⦄ ⦃η m R⦄, 0 < η →
  (∀ k, IsSmooth l' (L <| s ·) w (E · k)) → Akin f l' (L <| s ·) w η (fun j k => rowsOf (E j k)) R → (∀ᶠ j in l', ∀ k, size (L (s j)).p (E j k) ≤ m) →
    ∀ᶠ j in l', |value (t (s j)) (E j true) - value (t (s j)) (E j false)| ≤ K * (η + ε * m)

end FormsAsCovers.Summit.Robustness.Compare
