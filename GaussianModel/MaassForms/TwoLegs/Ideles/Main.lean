import GaussianModel.MaassForms.TwoLegs.Ideles.TransferCyclotomicCharacter
import GaussianModel.MaassForms.TwoLegs.Ideles.SplittingFields
import GaussianModel.MaassForms.TwoLegs.Frobenius.Main
import GaussianModel.MaassForms.Adelic.HaarMeasure
import GaussianModel.MaassForms.Adelic.HilbertSchmidt
import GaussianModel.MaassForms.Adelic.Operators.Unfolding
import GaussianModel.MaassForms.Factor.Spectrum
import GaussianModel.MaassForms.RichFields.Point

noncomputable section
namespace Maass.Legs
open GaussianFoundations GaussianFoundations.Integers Line Adelic Filter Topology Transfer
open Frobenius (conj_mem_group real_mem_group isClopen_group)
variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [NormedField E] {Q : Quadratic ℓ E} {F : Type} [Field F] [NumberField F] {L : Lin} [World L]
  {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {z : Z} {t : Q.ideles}

variable [Sheaves L] [Places L] (D : AutomorphicFormDictionary Q F) (A : Artin F N ℓ)

namespace AutomorphicFormDictionary

def rel : Subgroup (Z × Q.ideles) := A.rel.comap ((MonoidHom.id Z).prodMap (invMonoidHom.comp ((QuotientGroup.mk' _).comp D.idele)))

end AutomorphicFormDictionary

variable [Integers.Large L]
open AutomorphicFormDictionary

variable [ConstantOrbits]

end Maass.Legs
