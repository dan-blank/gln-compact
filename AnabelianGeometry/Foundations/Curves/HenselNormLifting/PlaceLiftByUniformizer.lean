import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.Curves.HenselNormLifting.PointsFromHensel
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem exists_redAt_of_placeReductionUnique {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (hRU : Api_RedUnit5G.{0}) (hset : IsClosedEquicharRankOneValuedField E O) (G : GoodRed E O F Fb) (hnd : G.NoDefect)
    (h : G.DegreeOnePlaceReductionUnique) (W : HPlace (IsLocalRing.ResidueField O) Fb) :
    ∃ V : HPlace E F, G.RedAt V W := by
  classical
  have : IsAlgClosed E := hset.1
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hset.2.2.1
  obtain ⟨-, -, hdivE, -, -, hallE, -⟩ := CBaseT_base E F G.fun_F
  obtain ⟨-, hunifB, hdivB, -, -, -, -⟩ := CBaseT_base _ Fb G.isFunField_reduction
  obtain ⟨tb, htb⟩ := hunifB W
  obtain ⟨⟨u, huA⟩, hu⟩ := G.res_surj tb
  have htb0 : tb ≠ 0 := fun h0 => Voc_unif_ne_zero W htb (by rw [h0, map_zero])
  have hu0 : u ≠ 0 := by
    rintro rfl
    apply htb0
    rw [← hu]
    exact map_zero G.res
  have hv : G.A.valuation u = 1 := by
    refine le_antisymm ((G.A.valuation_le_one_iff u).2 huA) (not_lt.1 fun hlt => htb0 ?_)
    rw [← hu]
    exact (G.res_eq_zero _).2 hlt
  obtain ⟨Du, hDu⟩ := hdivE u hu0
  have hr := hRU E O F Fb (closedRankOne_of_isClosedEquicharValuedField hset) inferInstance G hnd h u Du huA hv hDu
    (fun V _ => hallE V)
  rw [Defs_red_mem G huA, hu] at hr
  obtain ⟨Db, hDb⟩ := hdivB tb htb0
  have e := PadicSections.G.V.isDivOf_unique_of_exists_unif hunifB hr hDb
  have hW1 : Db W ≠ 0 := by
    intro h0
    have h3 := hDb W tb htb
    rw [h0, zpow_zero] at h3
    exact absurd h3 (ne_of_lt htb.1)
  rw [← e, PadicSections.G.V.redDiv_apply_eq_sum_support G h hallE] at hW1
  obtain ⟨V, -, hV⟩ := Finset.exists_ne_zero_of_sum_ne_zero hW1
  by_cases hc : G.redPt2 h V (hallE V) = W
  · exact ⟨V, hc ▸ (h V (hallE V)).1.choose_spec.1⟩
  · simp [hc] at hV

end G
end PadicSections
