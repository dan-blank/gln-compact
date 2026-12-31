import GaussianModel.RankTwo.LocalFactorComparison
import Reciprocity.LocalLanglands.Conjugates.Main
import Reciprocity.LocalLanglands.Conjugates.LocallyConstantIntegrals
import Reciprocity.LocalLanglands.Conjugates.Epsilon
import Reciprocity.LocalLanglands.Conjugates.RankinSelbergPairs
import Reciprocity.LocalLanglands.Conjugates.Henniart
import Reciprocity.LocalLanglands.Conjugates.ParabolicInduction
import Reciprocity.LocalLanglands.Conjugates.BernsteinZelevinsky
import Reciprocity.LocalLanglands.Conjugates.Parameters
import Reciprocity.LocalLanglands.Conjugates.FixedLine
import Reciprocity.LocalLanglands.Conjugates.NewVector
import Reciprocity.LocalLanglands.Conjugates.FinitePart
import Reciprocity.LocalLanglands.Conjugates.ChosenObjects
import Reciprocity.LocalLanglands.Conjugates.InfinitePlaces
import Reciprocity.LocalLanglands.Conjugates.Purity


namespace Collection.Top

open LocalLanglandsTheory.ConjugatesUnderAutComplex in
theorem conjugates : LocalLanglandsTheory.ConjugatesUnderAutComplex.Result :=
  have every := all (henniart psi_exists (epsilon integral) (pairs integral)) induction
  have loc := local_of LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal parameters every line newVector
  ⟨reciprocity.1.1, loc, global_of LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal reciprocity.2.2.2.1 parameters every loc (finitePart line newVector) choices infinity LocalLanglandsTheory.ConjugatesUnderAutComplex.pure⟩

end Collection.Top
