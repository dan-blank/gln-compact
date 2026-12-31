import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Tame.ApproximateCommutation
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.DefectRanks
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.NearbyPolarisationRegularity

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Tame

open CategoryTheory Limits RamanujanBound GenericFibreTheory.Rational Filter Topology Finset Transport Robustness.Ranks Robustness.Hodge Tests.Filtration
open Grand.Limit (Divisors IsConvex)
open Grand.Variety (late)
open _root_.FormsAsCovers.Summit.Near (EvenSiteBaseChange)

attribute [local instance] Abelian.hasFiniteBiproducts

variable {P α β : Type} [Fintype α] [Fintype β] [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y}
  {S : GrMod (Y.all.deg H) (Spaces 𝕋.base.Cᵐᵒᵖ)} {a b c g k u o : Deg H} {η ρ : ℝ} {𝒞 : Set (Deg H)} {i j : ℕ}

variable {Γ : GrMod (𝕋.base.flat.all.deg H) (Spaces 𝕋.base.flat.Cᵐᵒᵖ)} {W : Deg H → Spaces 𝕋.base.flat.Cᵐᵒᵖ} {φ : ∀ c, Γ.obj c ⟶ W c} {G : Deg H → Deg H → ℝ → Prop}

variable (X) in
def DominatedByMultiple (k : Deg H) (j : ℕ) (a : Deg H) : Prop := Dom (X.self.all.rich H) (j • k) a

theorem DominatedByMultiple.sub (p : DominatedByMultiple X k i a) (q : DominatedByMultiple X k j b) : DominatedByMultiple X k (i + j) (a - b) := (Dom.sub p q).congr

variable (S) in
def IsWide (k u : Deg H) (ρ η : ℝ) : Prop := ∀ ⦃j a⦄, DominatedByMultiple X k j a → j ≤ 9 * (d + 3) ^ 2 →
  Bijects S u ρ η a ∧ ∀ {g} (am : IsAmple (Y.all.rich H) g), DominatedByMultiple X k 1 g → koszulHomologyLength₃ am.axes S a ≤ η

variable (S) in
structure IsReady (k u o : Deg H) (ρ η : ℝ) : Prop where
  wide : IsWide S k u ρ η
  pos : 0 < η ∧ 0 < ρ
  big : X.IsBig u
  weak : ∃ c > (0 : ℝ), c • X.weak ≤ u
  step : DominatedByMultiple X k 1 u
  origin : DominatedByMultiple X k 1 o

namespace IsReady
variable (w : IsReady S k u o ρ η)
include w

theorem eqn (f : DominatedByMultiple X k j a) (l : j ≤ 9 * (d + 3) ^ 2 := by nlinarith) : isoError (S.act a (a + u) (Y.all.of u 1)) ≤ η :=
  (w.wide f l).1 (Y.all.one w.big.nonneg) (by simp [w.pos.2.le])

variable (cov : IsCover S Γ u o 𝒞 η G φ)
include cov

end IsReady

end FormsAsCovers.Summit.Far.Tame
