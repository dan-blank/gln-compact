import ArtinConjecture.GaloisFields.Statements.HidaSlices.MultiplicityOneWeights
import ArtinConjecture.SolubleLayers.ZetaCocycles.FormCusp
namespace ArtinSoluble.X.ZV

theorem SMOUnr_holds : ArtinGalois.HidaTowerFiniteness.SMOUnr := by
  rintro K _ n φ φ' - c' s s' h w a ⟨ψ, m, k⟩
  refine ⟨ψ, Submodule.span_mono ?_ m, k⟩
  refine fun χ ⟨_, c, e⟩ => ⟨s', c, ?_⟩
  filter_upwards [s, h, e] with v ⟨b, hb⟩ h e a ha
  suffices b = a from this ▸ e b hb
  obtain rfl | pos := n.eq_zero_or_pos
  · rw [Multiset.card_eq_zero.1 ha.1, Multiset.card_eq_zero.1 hb.1]
  · exact CyclicBaseChange.PartialLFunctionPoleOrder.sat_uniq ⟨n, pos, φ', c'⟩ (h b hb) ha

end ArtinSoluble.X.ZV
