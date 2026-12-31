import Mathlib
import AnabelianGeometry.Foundations.Curves.GoodReduction.ClosedRankOne
import AnabelianGeometry.Foundations.Curves.DivisorLifting.PrincipalDivisors

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

section
variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem redPt2_eq_of_redAt (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique) {V : HPlace E F}
    (hV : V.deg = 1) {W : HPlace (IsLocalRing.ResidueField O) Fb} (hW : G.RedAt V W) :
    G.redPt2 h V hV = W :=
  (h V hV).2 _ _ (h V hV).1.choose_spec.1 hW

theorem redDiv2_mapDomain_of_redAt (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique)
    (σ : HPlace (IsLocalRing.ResidueField O) Fb → HPlace E F) (h1 : ∀ W, (σ W).deg = 1)
    (hσ : ∀ W, G.RedAt (σ W) W) (B : HDiv (IsLocalRing.ResidueField O) Fb) :
    G.redDiv2 h (Finsupp.mapDomain σ B) = B := by
  induction B using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, ha, hb]
  | single W n =>
    rw [Finsupp.mapDomain_single]
    unfold GoodRed.redDiv2
    rw [Finsupp.liftAddHom_apply_single, dif_pos (h1 W), Finsupp.singleAddHom_apply,
      redPt2_eq_of_redAt G h (h1 W) (hσ W)]

end

end G
end PadicSections
