import Functoriality.SmallRank.Curves.DiagonalCurves.CharacterCounting
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
import Functoriality.SmallRank.Curves.MoretBailly.CongruentUnits
import Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Functoriality.SmallRank.Assembly.CuspForms.Main
import Functoriality.SmallRank.EllipticCurves.GaloisImage.Main
import Functoriality.SmallRank.EllipticCurves.RealJInvariant.AutomorphicInduction
import Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
section
open Finset
noncomputable section
namespace DiagonalCurves.JacobiSumHeckeCharacter

def DoubleFourierCoefficient (e : ℕ) (F : ℕ → ℕ → ℂ) (ξ η : ℂ) : ℂ :=
  (∑ a ∈ range e ×ˢ range e, F a.1 a.2 * ξ ^ a.1 * η ^ a.2) / (e : ℂ) ^ 2

def TT (e : ℕ) (F : ℕ → ℕ → ℂ) : Prop := ∀ ξ η : ℂ, ξ ^ e = 1 → η ^ e = 1 → IsIntegral ℤ (DoubleFourierCoefficient e F ξ η)

lemma TT.add {e : ℕ} {F G} (hF : TT e F) (hG : TT e G) : TT e (F + G) := fun ξ η h1 h2 => by
  have : DoubleFourierCoefficient e (F + G) ξ η = DoubleFourierCoefficient e F ξ η + DoubleFourierCoefficient e G ξ η := by
    simp only [DoubleFourierCoefficient, ← add_div, ← sum_add_distrib, Pi.add_apply, add_mul]
  rw [this]; exact (hF ξ η h1 h2).add (hG ξ η h1 h2)

lemma TT.neg {e : ℕ} {F} (hF : TT e F) : TT e (-F) := fun ξ η h1 h2 => by
  have : DoubleFourierCoefficient e (-F) ξ η = -DoubleFourierCoefficient e F ξ η := by
    simp only [DoubleFourierCoefficient, ← neg_div, ← sum_neg_distrib, Pi.neg_apply, neg_mul]
  rw [this]; exact (hF ξ η h1 h2).neg

lemma TT.zero {e : ℕ} : TT e 0 := fun ξ η _ _ => by
  have : DoubleFourierCoefficient e 0 ξ η = 0 := by simp [DoubleFourierCoefficient]
  rw [this]; exact isIntegral_zero

end DiagonalCurves.JacobiSumHeckeCharacter
end
end
