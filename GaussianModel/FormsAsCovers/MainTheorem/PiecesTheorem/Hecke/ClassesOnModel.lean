import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.VanishingSupports
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.PiecewisePolynomialClass
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.AmpleMass
import GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.AmpleDegree

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Hecke
open CategoryTheory RamanujanBound Filter Topology Transport Fibres FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Tests.Space (polar sup_div inf_div)
open FormsAsCovers.Tests.Cox (ob)
open FormsAsCovers.Near.Copy (whole)
open Period.Local (euler)
variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {Y : X.Over} {h : Deg H} {Ω : Set P} {Z U u υ f D D' G : P → ℝ}
  {r : ℝ} {N : ℕ} {L : List (P → ℝ)}

theorem eventually_polars_of_eventually_rich {Φ : Sheaves P → Prop} (k : ∀ᶠ T in (whole P).rich, Φ T) :
    ∀ᶠ H in polars P, ∀ T : Sheaves P, (∀ g : Deg H, IsConvex g.1 → g.1 ∈ T.Nef) → Φ T := by
  obtain ⟨s, l, c, k⟩ := mem_countableGenerate_iff.1 k
  choose! u m e using l
  exact ((eventually_countable_ball c).2 fun t o => polars_mem (Space.mem_div (m o))).mono fun H a T n => k fun t o => e o ▸ n ⟨_, a t o⟩ (m o)

variable (X) in
theorem polars_true {Φ : Sheaves P → Prop} (k : ∀ᶠ T in theories P d, Φ T) : ∀ᶠ H in polars P, ∀ Y : X.Over, Φ (theory H Y) :=
  (eventually_polars_of_eventually_rich (eventually_theories.1 k)).mono fun H k Y => k _ (fun g c => ⟨g, c, rfl⟩) (isTrue_theory H Y)

abbrev sized (am : IsAmple (Y.all.rich H) h) : Sheaves P := resize Y.Cᵐᵒᵖ (Y.all.cox H) (Y.all.regular H) rfl am

theorem sized_dom (am : IsAmple (Y.all.rich H) h) {g} (k : Dom (Y.all.rich H) (r • h) g) : (sized am).Dom r g.1 := ⟨⟨_, k.1, rfl⟩, _, k.2, rfl⟩

def points (N : ℕ) (L : List (P → ℝ)) : Tests.Poly P := (L.map fun υ => .X ((N : ℝ) • (υ ⊔ 0))).prod

def slow (u υ : P → ℝ) (L : List (P → ℝ)) : P → ℝ := |u| + ((υ :: L).map abs).sum + u ⊔ (υ ⊔ 0)

variable (X H) in
def IsPencil (A f : P → ℝ) : Prop := ∀ ⦃a b : Deg H⦄, a.1 = A → b.1 = f → ∀ᶠ q : ℕ in atTop, ∃ g : ℕ → ℕ, Tendsto (fun N => (g N / N : ℝ)) atTop (𝓝[>] 0) ∧
  ArePolar X (H := fun _ => H) atTop (fun N => polar H + N • a + q • g N • b) (g · • b)

end FormsAsCovers.Summit.Hecke
