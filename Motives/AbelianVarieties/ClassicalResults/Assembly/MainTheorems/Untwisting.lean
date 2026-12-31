import Motives.AbelianVarieties.ClassicalResults.Assembly.MainTheorems.OfFirstHypotheses
import Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.TraceField
import Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.ShimuraTaniyama
import Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.LocallyTrivialCharacter
import Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.DirectSummand
import Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.Pigeonhole
import Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.HalfTwistSlopes

namespace AbelianMotives.ClassicalResults₂
open ShtukaTheory.Abelian Hodge

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem untwist_of_halfTwist (hF : MainClauses.AbelianCuspForms.Faltings) (h : HalfTwist ℓ) : Untwist ℓ :=
  have u8 : U8 ℓ := direct_summand_weight_one_of_baseChange (u1c ℓ)
  untwist_of_halfTwist_slopes (u4 u8) (u5 ℓ) (u6 ℓ) u8 (classicalTheorems_of_faltings hF) (halfTwist_slopes_of_halfTwist (u1b ℓ) (u5a ℓ) (u5b ℓ) (classicalTheorems_of_faltings hF) h)

end AbelianMotives.ClassicalResults₂
