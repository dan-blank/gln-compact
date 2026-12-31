import GaussianModel.MaassForms.TwoLegs.Ideles.TransferCyclotomicCharacter
import GaussianModel.MaassForms.TwoLegs.Ideles.SplittingFields
import GaussianModel.MaassForms.TwoLegs.Frobenius.Main
import GaussianModel.MaassForms.Defs.Model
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

def Transfer.cyclotomic (χ : Z →ₜ* unitGroup ℓ) : Cyclotomic ℓ Z where
  χ := ⟨(Subgroup.subtype _).comp χ.toMonoidHom, continuous_subtype_val.comp χ.continuous⟩
  norm_eq z := (χ z).2
  real s := Units.ext <| Af.ext fun p =>
    (TotallyDisconnectedSpace.eq_of_continuous (fun s => ev p (χ (Z.real s)).1.1) (by fun_prop) s 0).trans (by simp)

variable [ConstantOrbits]

end Maass.Legs
