import GaussianModel.LanglandsGroup.Transfer
import GaussianModel.LanglandsGroup.Constants.Main
import GaussianModel.LanglandsGroup.CountableCovers.Main
import GaussianModel.LanglandsGroup.AmbientFields.Main
import GaussianModel.LanglandsGroup.Germs.FieldOfGerms
import GaussianModel.LanglandsGroup.HardSubspaces.HardFieldExists
import GaussianModel.LanglandsGroup.AmbientFields.Main
import GaussianModel.LanglandsGroup.PrimeDivisors.Main
import GaussianModel.LanglandsGroup.SplitPrimes.Main
import GaussianModel.LanglandsGroup.SlopeSteps.Main
import GaussianModel.LanglandsGroup.Tangent.Main

namespace LanglandsGroupTheory.Main
open GaussianFoundations GaussianFoundations.Integers

theorem theorem4 : Statement.CountablyManyCovers := fun L _ _ Θ => by
  refine ⟨(CountablyMany.countable Θ).mono ?_, CountablyMany.exists_absolute Θ⟩
  rintro F ⟨G, _, _, _, _, _, lie, ⟨E⟩⟩
  obtain ⟨Z, N, -, l, e, -⟩ := (fieldOfIntegers.2 L Θ).1.acts E lie
  exact ⟨Z, N, l, e⟩

theorem frobenius {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} (N : Cover Θ Z) : Statement.FrobeniusFacts N :=
  ⟨exists_frobenius N, .id N, @fun _ _ => likely_isFrobenius N⟩

end LanglandsGroupTheory.Main
