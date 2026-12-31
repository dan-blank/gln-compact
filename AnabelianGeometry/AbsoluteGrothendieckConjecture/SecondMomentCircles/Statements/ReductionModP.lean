import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Defs

namespace AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def PadicBinomialModP (i : ℕ) (y : ℤ_[p]) : ZMod p := PadicInt.toZMod (Ring.choose y i)

def PadicBinomialModPLevel : Prop :=
  ∀ N i : ℕ, i < p ^ N → ∀ y y' : ℤ_[p], ‖y - y'‖ ≤ InvPrimePow₂ p N → PadicBinomialModP p i y = PadicBinomialModP p i y'

def PadicBinomialModPAdd : Prop :=
  ∀ (n k : ℕ) (y z : ℤ_[p]), PadicBinomialModP p k (y + (p : ℤ_[p]) ^ n * z) =
    ∑ j ∈ Finset.range (k / p ^ n + 1), PadicBinomialModP p (k - p ^ n * j) y * PadicBinomialModP p j z

end
end AbsoluteGrothendieck.SecondMomentDistributions
