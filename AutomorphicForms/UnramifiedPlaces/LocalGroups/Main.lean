import AutomorphicForms.UnramifiedPlaces.LocalGroups.LocalLanglandsGroups
import GaussianModel.FiniteCovers.InfinitePlace.Uniqueness.Main
import GaussianModel.FiniteCovers.InfinitePlace.LocalGroup
import AutomorphicForms.UnramifiedPlaces.LocalGroups.OpenSubgroups
import AutomorphicForms.UnramifiedPlaces.LocalGroups.WeightOne

open GaussianFoundations GaussianFoundations.Integers

namespace UnramifiedPlaces
variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow}

theorem weightTwoAll : WeightTwoAll := fun _ _ _ _ h _ _ _ _ k => hasSpin_none h k

end UnramifiedPlaces
