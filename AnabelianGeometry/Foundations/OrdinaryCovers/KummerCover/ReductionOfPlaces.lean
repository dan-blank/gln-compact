import Mathlib
import AnabelianGeometry.Foundations.OrdinaryCovers.KummerCover.Statements
import AnabelianGeometry.Foundations.OrdinaryCovers.KummerCover.GaloisExtension
import AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.PlaceRestriction
import AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.RankOne

noncomputable section

namespace PadicSections
namespace Z

open B V Polynomial

section
variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem goodReduction_red_add₂ (G : GoodRed E O F Fb) {a b : F} (ha : a ∈ G.A) (hb : b ∈ G.A) :
    G.red (a + b) = G.red a + G.red b := by
  rw [Defs_red_mem G (add_mem ha hb), Defs_red_mem G ha, Defs_red_mem G hb, ← map_add]
  rfl

theorem goodReduction_red_mul₂ (G : GoodRed E O F Fb) {a b : F} (ha : a ∈ G.A) (hb : b ∈ G.A) :
    G.red (a * b) = G.red a * G.red b := by
  rw [Defs_red_mem G (mul_mem ha hb), Defs_red_mem G ha, Defs_red_mem G hb, ← map_mul]
  rfl

theorem goodReduction_red_prod (G : GoodRed E O F Fb) {ι : Type} [DecidableEq ι] (s : Finset ι)
    (x : ι → F) (hx : ∀ i, x i ∈ G.A) :
    G.red (∏ i ∈ s, x i) = ∏ i ∈ s, G.red (x i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Defs_red_mem G (one_mem _), ← map_one G.res]
    rfl
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj,
      goodReduction_red_mul₂ G (hx j) (prod_mem fun i _ => hx i), ih]

end

end Z
end PadicSections
