import ArtinConjecture.GaloisFields.ClassFieldTheory.NormCharacter.IdeleModels
import Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.NormLift
import Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.HeckeCharacterRestriction
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.NoLocalPole
import ArtinConjecture.GaloisFields.ClassFieldTheory.NormCharacter.AdelicAutomorphisms
import ArtinConjecture.GaloisFields.ClassFieldTheory.NormCharacter.FixedIdeles

open NumberField IsDedekindDomain ArtinGalois.AutZ
open scoped Classical
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace ArtinGaloisProofs.CharacterNormComposite

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

variable (k K) in
def NN : (RamanujanSelberg.Ad K)ˣ →* (RamanujanSelberg.Ad k)ˣ := (ofI k).comp ((AutomorphicRepresentationsGL.nmI k).comp (toI K))

end ArtinGaloisProofs.CharacterNormComposite

open ArtinGaloisProofs.CharacterNormComposite
