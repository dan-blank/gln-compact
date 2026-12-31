import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.ClassesOnModel

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Hecke
open CategoryTheory RamanujanBound Filter Topology Transport Fibres FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Tests.Space (polar sup_div inf_div)
open FormsAsCovers.Tests.Cox (ob)
open FormsAsCovers.Near.Copy (whole)
open Period.Local (euler)
variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Ω : Set P} {Z U u υ f A A' v : P → ℝ} {r C δ : ℝ} {L : List (P → ℝ)} {ξ : Tests.Poly P}

theorem dominates_add (h : (convex P).Dominates A u) (k : (convex P).Dominates A' v) : (convex P).Dominates (A + A') (u + v) :=
  ⟨add_add_add_comm A u A' v ▸ add_mem h.1 k.1, add_sub_add_comm A A' u v ▸ add_mem h.2 k.2⟩

theorem dominates_self (c : u ∈ (convex P).Convex) : (convex P).Dominates u u := ⟨add_mem c c, sub_self u ▸ zero_mem _⟩

theorem dominates_neg (h : (convex P).Dominates A u) : (convex P).Dominates A (-u) := ⟨h.2, sub_neg_eq_add A u ▸ h.1⟩

theorem dominates_abs (m : u ∈ units P) : (convex P).Dominates |u| (u ⊔ 0) :=
  (dominates_self ((convex P).sup_mem (unit_convex m) (zero_mem _))).mono <| by
    convert (convex P).sup_mem (unit_convex (neg_mem m)) (zero_mem _) using 1; exact sub_eq_of_eq_add' (posPart_add_negPart u).symm

namespace Class
variable {c : Class Z}

variable (c) in
def Times (D : P → ℝ) (ξ : Tests.Poly P) : Prop :=
  ∀ᶠ T in (whole P).rich, ∀ ⦃χ t⦄, T.Additive (fun _ => True) χ → c.Gives T χ t → ∀ M, T.res D t M = T.op ξ χ M

variable (X L) in
theorem Times.value {D} (k : c.Times D ξ) : ∀ᶠ H in polars P, ∀ {Y : X.Over} {N t}, c.Gives (theory H Y) ((theory H Y).op (points N L) euler) t →
    ∀ E, value (polyTest d H ξ L N) E = N * (theory H Y).res D t (ob E) := (polars_true X (eventually_theories_of_rich k)).mono fun H k Y _ _ g E => by
  rw [value_poly, k Y ((thick_top (T := theory H Y)).additive_op (sized_euler .polar).1 _) g]

variable (X L) in
theorem PolynomialsVanishOn.model {F} (k : c.PolynomialsVanishOn d F) : ∀ᶠ H in polars P, ∀ (Y : X.Over) N, ∃ t, c.Gives (theory H Y) ((theory H Y).op (points N L) euler) t ∧
    ∀ M, (theory H Y).LiesOn Z M → (theory H Y).LiesOn F M → t M = 0 :=
  (polars_true X k).mono fun H k Y _ => k Y ((thick_liesOn Z).exists_op ((Y.all.cox H).isTest_chi (R := Y.Cᵐᵒᵖ) (Y.all.regular H) _) _).choose_spec

theorem PolynomialsVanishOn.mono {F F'} (k : c.PolynomialsVanishOn d F) (dZ : Z ∈ (whole P).Div) (dF : F' ∈ (whole P).Div) (l : Within Z F' F) : c.PolynomialsVanishOn d F' :=
  (Eventually.and k (eventually_theories_of_rich (Space.eventually_inf dZ dF))).mono fun _ k _ _ t => (k.1 t).imp fun _ g => ⟨g.1, fun M a b => g.2 M a (on_right M (l.liesOn M (k.2 M a b)))⟩

end Class
end FormsAsCovers.Summit.Hecke
