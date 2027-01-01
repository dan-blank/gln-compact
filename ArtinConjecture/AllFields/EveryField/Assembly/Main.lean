import ArtinConjecture.AllFields.EveryField.Assembly.ArtinTheorems
import ArtinConjecture.AllFields.EveryField.Assembly.InductionToRationals
import ArtinConjecture.AllFields.EveryField.Assembly.VaryingPrime
import ArtinConjecture.AllFields.EveryField.Assembly.GaloisCase
namespace ArtinAllFields.EF.Top

theorem main (P : Proportion) : ArtinGalois.Head.Main ∧ EF.Head :=
  let ⟨_, _, _, L⟩ := nodes.main.llc.2.2.1
  have V := Vary.main nodes.base nodes.main nodes.ops L unramifiedParameterMatch_holds a01 P
  let ⟨g, e52⟩ := galoisMain_and_weakInductionExists nodes (galoisInducibility nodes V)
  ⟨g, head nodes V e52⟩

end ArtinAllFields.EF.Top
