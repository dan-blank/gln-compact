import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Tame.Charts

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Tame

open CategoryTheory Limits RamanujanBound GenericFibreTheory.Rational Filter Finset Transport Robustness.Ranks Robustness.Hodge Tests.Filtration
open Grand.Limit (Divisors IsConvex)

attribute [local instance] Abelian.hasFiniteBiproducts

variable {P : Type} [Divisors P] {d n : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : Summit.Near.EvenSiteBaseChange Y}
  {S : GrMod (Y.all.deg H) (Spaces 𝕋.base.Cᵐᵒᵖ)} {c h k u o : Deg H} {η ρ ε : ℝ} {𝒞 : Set (Deg H)}
  {Γ N : GrMod (𝕋.base.flat.all.deg H) (Spaces 𝕋.base.flat.Cᵐᵒᵖ)} {W : Deg H → Spaces 𝕋.base.flat.Cᵐᵒᵖ} {φ : ∀ c, Γ.obj c ⟶ W c} {G : Deg H → Deg H → ℝ → Prop}

variable (S o φ ε) in
structure Agrees (p : Γ ⟶ N) (b : Deg H) : Prop where
  le : len (N.obj b) ≤ len (S.obj (b + o)) + ε
  onto : len (S.obj (b + o)) - rank (φ b) ≤ ε
  blocks {α β : Type} [Fintype α] [Fintype β] {a} (x : α → β → _) : blockMatrixRank (fun i j => Γ.act a b (x i j) ≫ φ b) ≤ blockMatrixRank (N.act a b <| x · ·) + Fintype.card β * ε

theorem Agrees.rank_le {p : Γ ⟶ N} {b} (g : Agrees S o ε φ p b) (a s) : rank (Γ.act a b s ≫ φ b) ≤ rank (N.act a b s) + ε := by
  simpa [blockMatrixRank_unit] using g.blocks (a := a) fun _ _ : Unit => s

theorem Agrees.ge {p : Γ ⟶ N} {b} (g : Agrees S o ε φ p b) : len (S.obj (b + o)) ≤ len (N.obj b) + 2 * ε := by
  have := g.rank_le b 1
  simp only [GrMod.act_one, Category.id_comp, rank_id] at this; linarith [g.onto]

end FormsAsCovers.Summit.Far.Tame
