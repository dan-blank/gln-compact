import Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.PointIdeals
import Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.RepeatedRootDiscriminant
import Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.TorsionToGalois
import Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.TorsionPointLimits
import Reciprocity.RegularWeight.Algebra.Patching.FirstOrderDeterminant
section

noncomputable section
namespace NormFunctor.C

theorem degreeShiftingWeakening_holds : NormFunctor.C.DegreeShiftingWeakening := by
  intro h m A
  obtain ⟨lo, hi, hle, H⟩ := h m A
  refine ⟨lo, hi, hle, ?_⟩
  intro L _ _ l _ ι wt J S E₀ R' π' hm hmu hA hF hG hJ hwt hcsd hatt hspan hprin hfix hfrob M u hh δ₀ h1 h2 h3
    h4 h5 h6
  obtain ⟨E₂, h', Kn, c₀, a1, a2, a3, a4, H2⟩ :=
    H L l ι wt J S E₀ R' π' hm hmu hA hF hG hJ hwt hcsd hatt hspan hprin hfix hfrob M u hh δ₀ h1 h2 h3 h4 h5 h6
  refine ⟨E₂, h', Kn, c₀, a1, a2, a3, a4, ?_⟩
  intro c hc E hE fdE hR V _ _ ρC d W θ' T q ιq hwt' hlat hTV hout
  obtain ⟨s, N₁, cg, ε', Kf, hε', H3⟩ := H2 c hc E hE fdE hR V ρC d W θ' T q ιq hwt' hlat hTV hout
  refine ⟨s, N₁, cg, ε', Kf, hε', fun n b Q Y hbn hQ hφ hTw => ?_⟩
  obtain ⟨g, 𝔍, hd⟩ := H3 n b Q Y hbn hQ hφ hTw
  exact ⟨g, 𝔍, NormFunctor.DegreeShiftingLevelRestriction.degreeShiftingLevel_of_charpoly (by omega) W θ' T _ R' N₁ cg ε' Kf _ _ b Q Y g 𝔍 Set.subset_union_left hd⟩

end NormFunctor.C

end
end
