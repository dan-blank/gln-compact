import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Tame.FreeModuleMaps
import GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.ConstantExtension.RegularSubmodule

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Tame

open CategoryTheory Limits RamanujanBound GenericFibreTheory.Rational QuaternionForms Grand.Limit Filter Topology Model Model.Over _root_.FormsAsCovers.Summit.Near
open GaussianFoundations GaussianFoundations.Laurent Grand.Variety
open FormsAsCovers.Rate.Fast (toSpaces)
open scoped Matrix

local notation "I" => ℕ × ℕ × ℕ

variable {P α β : Type} [Fintype α] [Fintype β] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {n : Deg H → ℕ}
  {R : Matrices Y.all 𝕋.base.C n} (S : GrMod (Y.all.deg H) (Spaces 𝕋.base.Cᵐᵒᵖ)) {a b h u o : Deg H} {r η ρ : ℝ} {pos : 0 < r} {𝒞 : Set (Deg H)}

def Bijects (u : Deg H) (ρ η : ℝ) (a : Deg H) : Prop := ∀ ⦃s⦄, s ∈ Y.all.sec u → 1 - ρ ≤ ‖Y.fn s‖ → isoError (S.act a (a + u) (Y.all.of u s)) ≤ η

def IsScalar (x : 𝕋.base.flat.Ring) (y : ℕ → Subring.center Y.Ring) : Prop :=
  ∃ D Q, X.Near D Q ∧ 𝕋.IsSlow Q (fun q => 𝕋.change.hom (Y.fn (y q.1))) ∧ mk₃ (fun q => 𝕋.change.hom (Y.fn (y q.1))) = 𝕋.base.flat.fn x

structure IsCover (Γ : GrMod (𝕋.base.flat.all.deg H) (Spaces 𝕋.base.flat.Cᵐᵒᵖ)) (u o : Deg H) (𝒞 : Set (Deg H)) (η : ℝ) (G : Deg H → Deg H → ℝ → Prop) {W : Deg H → _}
    (φ : ∀ c, Γ.obj c ⟶ W c) : Prop where
  le {a : Deg H} : a ∈ 𝒞 → rank (φ a) ≤ len (S.obj (a + o))
  onto : len (S.obj (0 + o)) ≤ rank (φ 0) + 8 * η
  stable {a b : Deg H} : a ∈ 𝒞 → b ∈ 𝒞 → ∀ s, rank (kernel.ι (φ a) ≫ Γ.act a b s ≫ φ b) ≤ 24 * η
  kill {a b : Deg H} : a ∈ 𝒞 → b ∈ 𝒞 → a.1 ≤ b.1 →
    rank (Γ.act a b (𝕋.base.flat.all.of (b - a) 1) ≫ φ b) ≤ rank (S.act (a + o) (b + o + u) (Y.all.of (b - a + u) 1)) + 6 * η
  blocks {a b : Deg H} : a ∈ 𝒞 → b ∈ 𝒞 → ∀ {α β : Type} [Fintype α] [Fintype β] {x : α → β → _} {y : α → β → _} {r : ℝ},
    (∀ i j, x i j ∈ 𝕋.base.flat.all.sec ↑(b - a) ∧ IsScalar (x i j) (y i j)) →
    (∀ᶠ n in late, (∀ i j, (y i j n).1 ∈ Y.all.sec ↑(b - a + u)) ∧ r ≤ blockMatrixRank fun i j => S.act (a + o) (b + o + u) (Y.all.of (b - a + u) (y i j n))) →
    r ≤ blockMatrixRank (fun i j => Γ.act a b (𝕋.base.flat.all.of (b - a) (x i j)) ≫ φ b) + Fintype.card α * (len (S.obj (a + o)) - rank (φ a) + Fintype.card β * (5 * η))
  unit {a b : Deg H} {r : ℝ} : a ∈ 𝒞 → b ∈ 𝒞 → IsConvex (b - a).1 → G (a + o) (b + o + u) r → ∀ s ∈ 𝕋.base.flat.all.sec ↑(b - a), IsUnit s →
    len (S.obj (b + o + u)) ≤ rank (Γ.act a b (𝕋.base.flat.all.of (b - a) s) ≫ φ b) + (len (S.obj (a + o)) - rank (φ a)) + r + 6 * η

variable {S}

variable (𝕋 pos) in
theorem hasRows : Rate.Fast.HasRows (Free.module 𝕋.base pos H) := fun a => (Free.isPlain.isOver a).finite

variable (𝕋 pos u) in
abbrev free := (toSpaces.obj ⟨_, hasRows (H := H) 𝕋 pos⟩).twist u

namespace Maps
variable (F : Maps R h u o pos 𝒞 (2 * η))

abbrev hom (c : Deg H) : (free 𝕋 u pos).obj c ⟶ sp (free_ne_top (Fin (n (c + o))) _) := spMap (hasRows 𝕋 pos (c + u)) _ (F.φ c)

variable (k : Shows R S) (big : X.IsBig u) (ρ0 : 0 < ρ) (η0 : 0 < η) (first : Bijects S u ρ η h) (rest : ∀ c ∈ 𝒞, Bijects S u ρ η (c + o) ∧ Bijects S u ρ η (c + o + u))
  (ma : a ∈ 𝒞) (mb : b ∈ 𝒞) {τ : I → Y.Ring} {s : 𝕋.base.flat.Ring}
include k rest

include big ρ0 η0 first

include ma mb

variable (large : X.IsBig H) (wide : ∃ δ > (0 : ℝ), δ • H.1 ≤ u)
include large wide

end Maps

end FormsAsCovers.Summit.Far.Tame
