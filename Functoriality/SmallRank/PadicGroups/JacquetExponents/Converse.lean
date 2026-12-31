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
theorem SegmentExponentVanishing.jac (k : CharactersWithLocalConditions.Fld) [NumberField k] (π : AutomorphicRepresentationsGL.UC k) (v : Pl k) (h : CasselmanExponentBound₂ (π.1.2.loc v)) :
    SymmetricPowerDeduction.Loc.IsTemperedParameter₂ ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) := by
  obtain ⟨M, s, -⟩ := AutomorphicTensorProduct.TensorProductFromCohomology.unitaryCuspSmallCentres_holds k (AutomorphicTensorProduct.cf π.1.2 π.2.1) v π.2.2
  exact ((GT.smfCoh LocalLanglandsCorrespondence.Top.coh LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).2 k (AutomorphicTensorProduct.cf π.1.2 π.2.1) v π.2.2).2.1.1
    ⟨M, s, SegmentExponentVanishing.segment_exponent_zero_of_casselmanBound (x := WeilDeligneTheory.ptV k v) π.2.1 (LocalHarmonicAnalysis.locAll.1 k _ π.1.2 v).1.1 h (AutomorphicTensorProduct.cc_unit π.2.2 v) s⟩
end RamanujanSelberg
