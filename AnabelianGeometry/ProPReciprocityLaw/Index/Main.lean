import AnabelianGeometry.ProPReciprocityLaw.Index.Harnack.Main
import AnabelianGeometry.ProPReciprocityLaw.Index.Hodge.Superharmonic
import AnabelianGeometry.ProPReciprocityLaw.Index.Hodge.Rigidity
import AnabelianGeometry.ProPReciprocityLaw.Index.Discriminant.Main
import AnabelianGeometry.ProPReciprocityLaw.Index.Variation.Main
import AnabelianGeometry.ProPReciprocityLaw.Index.Specialise.Constants
import AnabelianGeometry.ProPReciprocityLaw.Index.Specialise.Varieties
import AnabelianGeometry.ProPReciprocityLaw.Index.Taylor.Main
import AnabelianGeometry.ProPReciprocityLaw.Index.Large.Main
import AnabelianGeometry.ProPReciprocityLaw.Index.Data.Main


namespace MainClauses.AnabelianReciprocity.ProP.Index

theorem discriminantBound : DiscriminantBound :=
  discriminantBound_of thickPartConnected harnackInequality hodgeFormLaws gramSuperharmonic

variable {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p])

theorem monodromyIsLarge : MonodromyIsLarge ι :=
  monodromyIsLarge_of ι discriminantBound (rigidity_of harnackInequality) variationExists liftsExist
    varietiesSpecialise

theorem monodromyExists : MonodromyExists ι :=
  monodromyExists_of (constantFieldIsSmall ι) (monodromyIsLarge ι)

end MainClauses.AnabelianReciprocity.ProP.Index
