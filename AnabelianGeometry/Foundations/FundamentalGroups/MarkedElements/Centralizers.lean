import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.MarkedElements.Transport
import AnabelianGeometry.Foundations.GaloisCohomology.KummerCocycles.InertiaGenerators
import AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.TorsionFreeMagnus
import AnabelianGeometry.Foundations.GroupTheory.MagnusMap.TruncatedMagnusMap
import AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.FreeProLGroup
import AnabelianGeometry.Foundations.GroupTheory.GradedLieRing.LieRing
import AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.GradedAction

noncomputable section

namespace PadicSections
namespace G
namespace TypeZeroMarkedElements

open B HR GenusZeroPrimeToP
open Pointwise

theorem mk_eq (l : ℕ) {k' : Type} [Field k'] {n : ℕ} (a : Fin n → Option k') (x : Fin n → HR.MarkedLineGaloisGroup l a)
    (h : MarksAreInertia l a x) : PuncturedLineFrobeniusOrbits.AreInertiaGenerators l a x := by
  intro i
  obtain ⟨W, hW, f, hf⟩ := h i
  refine ⟨ptCuspA_act f⁻¹ W, ?_, ?_⟩
  · obtain ⟨V, hV, hVe⟩ := hW
    exact ⟨V, hV, (CyclicQuotientCountsTransferProof.comap_act f⁻¹ W).trans hVe⟩
  · rw [CyclicQuotientCountsTransferProof.stab_act, hf]
    ext g
    constructor
    · intro hg
      refine ⟨f * g * f⁻¹, ?_, ?_⟩
      · exact ⟨g, hg, rfl⟩
      · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group
    · rintro ⟨h, ⟨g', hg', rfl⟩, rfl⟩
      convert hg' using 1
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, MulAut.smul_def,
        MulDistribMulAction.toMonoidEnd_apply, MulDistribMulAction.toMonoidHom_apply]
      rw [show f⁻¹ * (f * g' * f⁻¹) * f⁻¹⁻¹ = g' by group]; exact Iff.rfl

end TypeZeroMarkedElements
end G
end PadicSections
