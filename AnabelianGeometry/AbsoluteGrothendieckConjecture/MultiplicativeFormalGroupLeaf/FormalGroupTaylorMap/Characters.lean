import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.FormalGroupTaylorMap.IntegralCoefficients
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.TateAlgebra
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.BinomialSeries.Properties

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.De

noncomputable section

open MvPowerSeries

section Ring

variable (R : Type*) [CommRing R]

theorem mulTaylorMap_map {A B : Type*} [CommRing A] [CommRing B] (h : A →+* B)
    (f : MvPowerSeries (Fin 1) A) :
    map (map h) (mulTaylorMap A f) = mulTaylorMap B (map h f) := by
  ext J K
  obtain ⟨n, rfl⟩ : ∃ n, J = Finsupp.single 0 n := ⟨J 0, finOne_eq_single_apply_zero J⟩
  rw [coeff_map, coeff_map, coeff_coeff, coeff_coeff]
  have hm : (mulGroupLawSeries A).map h = mulGroupLawSeries B := by
    simp [mulGroupLawSeries, map_X]
  have key := map_subst (hasSubst_mulGroupLawSeries A) (h := h) f
  simp only [hm] at key
  rw [← key, coeff_map]

end Ring

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.De
