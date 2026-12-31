import GaussianModel.FiniteCovers.MainTheoremPart01
import GaussianModel.FiniteCovers.Assembly.Purity.WeilNumbers
import GaussianModel.FiniteCovers.MainTheoremPart03
import GaussianModel.FiniteCovers.Assembly.Purity.Companions
import GaussianModel.FiniteCovers.Assembly.Reciprocity
import GaussianModel.FiniteCovers.Converse.Main

namespace FiniteCoverTheory.Main
open Statement

theorem reciprocity : Covers.Reciprocity := Join.reciprocity

theorem one_prime : Covers.OnePrime := Join.onePrime

theorem integral : Covers.Integral := Join.integral

theorem motivic : Covers.Motivic := Join.motivic

theorem conjugates : Covers.Conjugates := Join.conjugates

end FiniteCoverTheory.Main
