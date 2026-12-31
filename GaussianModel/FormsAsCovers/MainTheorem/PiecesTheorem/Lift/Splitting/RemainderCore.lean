import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Splitting.Subquotients
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.NearbyPolarisationRegularity

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Split

open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound RamanujanBound.Axes Finset Filter Topology Products GenericFibreTheory.Rational
open Products.Rough (HasLengths ex dm ex_of_le ex_eq ex_eq' ex_nonneg ex_mono convex_add convex_smul convex_nsmul convex_of)
open Grand.Limit (Divisors IsConvex)
open Transport (Same IsAmple Dom injective cost)
open Transport.Frame (rowsOf)
open FormsAsCovers.Shear (tw)
open scoped Grand.GradedComplexes
open Robustness.Ranks hiding koszulHomologyLength₃ koszulHomologyLength_nonneg₂ abs_koszulHomologyLength_sub_le_sum_isoError

variable {P K ι : Type} [Divisors P] [OpField K] {d L N : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}
  {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] {U : GradedSubmodules M} {a b c g h o x y z w : Deg H} {m δ η : ℝ} {κ : Kind (Y.all.deg H)}

structure Degrees (L : ℕ) (y g z w : Deg H) : Prop where
  cv : IsConvex y.1 ∧ IsConvex g.1
  le : y ≤ g
  step : 3 • z ≤ g
  near : L • (g - y) ≤ w

attribute [local irreducible] sq sqMap

local notation "𝐞" => 3 • z + 2 • 2 • w

section
variable {S V W Z : GrMod (Y.all.deg H) (Spaces Kᵐᵒᵖ)}

def twistMap (c : Deg H) (f : V ⟶ W) : V.twist c ⟶ W.twist c := ⟨fun a => f.app (a + c), fun _ _ => f.comm _ _⟩

theorem error_lift (i : S ⟶ V) (f : V ⟶ W) (g : V ⟶ Z) : isoError ((biprod.lift (twistMap c f) (twistMap c g)).app a) ≤ len (V.obj (a + c)) + len (W.obj (a + c)) +
    len (Z.obj (a + c)) - 2 * (RamanujanBound.rank (f.app (a + c)) + RamanujanBound.rank ((i ≫ g).app (a + c)) - RamanujanBound.rank ((i ≫ f).app (a + c))) := by
  have key {S V W Z : GrMod (Y.all.deg H) (Spaces Kᵐᵒᵖ)} (i : S ⟶ V) (f : V ⟶ W) (g : V ⟶ Z) : isoError ((biprod.lift f g).app a) ≤
      len (V.obj a) + len (W.obj a) + len (Z.obj a) - 2 * (RamanujanBound.rank (f.app a) + RamanujanBound.rank ((i ≫ g).app a) - RamanujanBound.rank ((i ≫ f).app a)) := by
    have x := RamanujanBound.rank_frobenius (i.app a) ((biprod.lift f g).app a) ((biprod.fst : W ⊞ Z ⟶ W).app a)
    have y := rank_comp_le_left (i.app a ≫ (biprod.lift f g).app a) ((biprod.snd : W ⊞ Z ⟶ Z).app a)
    simp only [← GrMod.comp_app, Category.assoc, biprod.lift_fst, biprod.lift_snd] at x y
    rw [isoError_eq, len_sum]; linarith only [x, y]
  exact key (twistMap c i) (twistMap c f) (twistMap c g)

end

theorem error_compl {A B : GradedSubmodules M} (l : U ≤ A) (n : U ≤ B) (p : row (A ⊔ B) (a + c) ≤ δ + δ) (q : ex ((A ⊓ B).1 (a + c)) (U.1 (a + c)) ≤ δ + δ) :
    isoError ((biprod.lift (twistMap c (sqMap (le_refl ⊤) l)) (twistMap c (sqMap (le_refl ⊤) n))).app a) ≤ 4 * δ := by
  refine (error_lift (a := a) (c := c) (sqMap (le_top (a := A)) (le_refl U)) (sqMap (le_refl ⊤) l) (sqMap (le_refl ⊤) n)).trans ?_
  have rk {Z : GradedSubmodules M} (k : U ≤ Z) : RamanujanBound.rank ((sqMap (le_top (a := A)) (le_refl U) ≫ sqMap (le_refl ⊤) k).app (a + c)) = ex (A.1 (a + c)) (Z.1 (a + c)) :=
    (congrArg (fun f => RamanujanBound.rank (GrMod.Hom.app f (a + c))) (sqMap_comp (le_top (a := A)) (le_refl U) (le_refl ⊤) k)).trans (rank_sqMap ..)
  have size (Z : GradedSubmodules M) := len_sq (Z := ⊤) (U := Z) (a := a + c)
  have eq := congr($(size U) + $(size A) + $(size B) - 2 * ($(rank_sqMap (a := a + c) (le_refl ⊤) l) + $(rk n) - $(rk l)))
  suffices ex ⊤ (U.1 (a + c)) + ex ⊤ (A.1 (a + c)) + ex ⊤ (B.1 (a + c)) -
    2 * (ex ⊤ (A.1 (a + c)) + ex (A.1 (a + c)) (B.1 (a + c)) - ex (A.1 (a + c)) (A.1 (a + c))) ≤ 4 * δ from eq.trans_le this
  clear eq rk size
  replace p : ex ⊤ (A.1 (a + c) ⊔ B.1 (a + c)) ≤ δ + δ := p
  replace q : ex (A.1 (a + c) ⊓ B.1 (a + c)) (U.1 (a + c)) ≤ δ + δ := q
  rw [ex_of_le (le_inf (l _) (n _))] at q
  generalize A.1 (a + c) = A, B.1 (a + c) = B, U.1 (a + c) = U at p q
  rw [ex_of_le le_top] at p
  rw [ex_of_le le_top, ex_of_le le_top, ex_of_le le_top, ex_of_le (le_refl A)]
  linarith only [p, q, ex_eq A B, ex_eq' A B]

def Links (κ : Kind (Y.all.deg H)) {V W : GrMod (Y.all.deg H) (Spaces Kᵐᵒᵖ)} (f : V ⟶ W) (a : Deg H) (m η : ℝ) : Prop :=
  len (V.obj a) ≤ m ∧ κ.Inverts V a ∧ κ.Inverts W a ∧ isoError (f.app a) ≤ η

section
variable {V W : GrMod (Y.all.deg H) (Spaces Kᵐᵒᵖ)}

theorem Links.twist {f : V ⟶ W} (k : Links κ f (a + c) m η) : Links κ (twistMap c f) a m η := ⟨k.1, inverts_twist k.2.1, inverts_twist k.2.2.1, k.2.2.2⟩

end

end FormsAsCovers.Summit.Prime.Split
