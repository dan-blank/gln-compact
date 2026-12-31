import GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.ConstantExtension.CommutingMatrix
import GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.ConstantExtension.NearlySurjective

noncomputable section

namespace FormsAsCovers.Summit.Far.Tame

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over Matrix Set _root_.FormsAsCovers.Summit.Near
open Submodule (span)
open Free (κ pad vec FreeAmbientModule)
open scoped ENNReal

local notation "I" => ℕ × ℕ × ℕ

section
variable {K α β : Type} [OpField K] [Fintype α] [Fintype β]

def lim : (I → K) →+* UltraPower (UltraPower (UltraPower K late) late) late := (MulSemiringAction.toRingHom 𝔖 _ regroup).comp mk₃

end

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {n : Deg H → ℕ} (R : Matrices Y.all 𝕋.base.C n)
  {a b c h u : Deg H} {s : Y.Ring} {ε η ρ : ℝ}

abbrev row (a : Deg H) := Mx.img (R.act a a 1)

def Thick (u : Deg H) (ρ η : ℝ) (a : Deg H) : Prop := ∀ ⦃s⦄, s ∈ Y.all.sec u → 1 - ρ ≤ ‖Y.fn s‖ →
  Rk (row R a ⊓ (Mx.lin (R.act a (a + u) s)).ker) ⊥ ≤ .ofReal η ∧ Rk (row R (a + u)) (Mx.img (R.act a (a + u) s)) ≤ .ofReal η

def Commutes (ξ : Fin (n h) → 𝕋.base.C) : Prop := ∀ c, R.act h h (Y.const c) *ᵥ ξ = op (ev (𝕋.change.j (.mk late c))) • ξ

def actHom (a b : Deg H) : Y.all.sec ↑(b - a) →+ Matrix (Fin (n b)) (Fin (n a)) 𝕋.base.C := .mk' (R.act a b ·) fun s t => R.add s.2 t.2

@[simp] theorem act_zero : R.act a b 0 = 0 := (actHom R a b).map_zero

variable {R}

variable (R) in
structure Seed (h : Deg H) {r : ℝ} (pos : 0 < r) where
  ξ : I → Fin (n h) → 𝕋.base.C
  odd (q : I) : Commutes R (ξ q)
  small (q : I) : op (od (corner 𝕋.base.C (κ 𝕋.base pos q))) • ξ q = ξ q

namespace Seed
variable {r : ℝ} {pos : 0 < r} (t : Seed R h pos) {q : I}

abbrev pair (q : I) (b : Deg H) (s : Y.all.sec ↑(b - h)) := (ev (𝕋.change.hom (Y.fn s)), R.act h b s *ᵥ t.ξ q)

end Seed

end FormsAsCovers.Summit.Far.Tame
