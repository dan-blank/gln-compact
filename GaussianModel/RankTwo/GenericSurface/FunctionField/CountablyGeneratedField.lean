import GaussianModel.Foundations.LargeExtensions.TransferFromExtension
import GaussianModel.Foundations.Limit.Main
import GaussianModel.Foundations.Limit.Swaps
import GaussianModel.Foundations.Moduli.Subcurve.Swaps
import GaussianModel.Foundations.Moduli.Integers.Fields
import GaussianModel.MaassForms.RichFields.GenericMaps
import GaussianModel.MaassForms.RichFields.SubfieldConstants
import GaussianModel.MaassForms.RichFields.Subfield
import GaussianModel.MaassForms.RichFields.AmbientField

noncomputable section
namespace RankTwoForms.Generic
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Lin.Sub Equiv
open GaussianFoundations.Integers (constants)

section
variable {Ω : Lin} [Sited Ω] {F N : SubField Ω} {ι : Type} [Finite ι]

def IsSeparable (F : SubField Ω) : Prop := ∃ (I : Type) (_ : Countable I) (s : I → Type) (_ : ∀ i, Finite (s i)) (A : ∀ i, Ω.Sub (s i)), F = .gen A

theorem IsSeparable.single (X : Ω.Sub ι) : IsSeparable (.single X) := ⟨Unit, inferInstance, _, inferInstance, fun _ => X, iSup_const.symm⟩

theorem IsSeparable.iSup {J : Type} [Countable J] {F : J → SubField Ω} (h : ∀ j, IsSeparable (F j)) : IsSeparable (⨆ j, F j) := by
  choose I _ s _ A e using h
  exact ⟨Σ j, I j, inferInstance, _, inferInstance, fun i => A i.1 i.2, by simp only [e, SubField.gen, iSup_sigma]⟩

theorem IsSeparable.sup (h : IsSeparable F) (h' : IsSeparable N) : IsSeparable (F ⊔ N) := sup_eq_iSup F N ▸ .iSup (Bool.forall_bool.2 ⟨h', h⟩)

end

variable {L : Lin} [World L] [HasCopies L] {F : SubField L}

end RankTwoForms.Generic
