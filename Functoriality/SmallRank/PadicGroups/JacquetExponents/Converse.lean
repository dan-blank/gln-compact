import Functoriality.SmallRank.Statements.CuspForms.Converses
import Functoriality.SmallRank.PadicGroups.JacquetExponents.Segments
import Functoriality.SmallRank.AutomorphicForms.SatakeForm.TemperedParameters
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
import Functoriality.SmallRank.Assembly.RamanujanSelbergGL2.FromCohomology
import Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.Main
open Filter NumberField
set_option backward.isDefEq.respectTransparency false
namespace RamanujanSelberg
theorem strongMultiplicityOneSatake_holds : StrongMultiplicityOneSatake := fun K _ _ n π π' n0 h v => by
  obtain ⟨e, k⟩ := RankinSelbergTheory.Main.isobaric_strong_multiplicity_one K 1 1 (fun _ => n) (fun _ => n) (fun _ => π) (fun _ => π') (fun _ => n0) (fun _ => n0) rfl (by
    filter_upwards [h, (LocalHarmonicAnalysis.flathAll K n π).unr, (LocalHarmonicAnalysis.flathAll K n π').unr] with v e a b
    obtain ⟨-, l, s, t⟩ := satakeLocalComponentProperties_holds K n π v
    obtain ⟨-, l', s', t'⟩ := satakeLocalComponentProperties_holds K n π' v
    obtain ⟨α, p⟩ := s.1 (a _ l)
    obtain ⟨α', p'⟩ := s'.1 (b _ l')
    exact ⟨fun _ => α, fun _ => α', fun _ => p, fun _ => p', by simp only [← t α p, ← t' α' p', e]⟩)
  obtain ⟨_, u⟩ := k 0
  obtain rfl : π = π' := LocalHarmonicAnalysis.multiplicityOne₄ K n _ _ u
  exact ⟨⟨.refl _ _, fun _ _ => rfl⟩, .rfl, rfl⟩
end RamanujanSelberg
