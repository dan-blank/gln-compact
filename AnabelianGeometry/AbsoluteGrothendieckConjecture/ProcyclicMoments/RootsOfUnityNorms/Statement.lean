import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.Statement

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.RootsOfUnityNorms
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def RhoProperty : Prop :=
  ∀ (e : ℕ) (ζ : ℂ_[p]), IsPrimitiveRoot ζ (p ^ e) → ∀ u : ℕ, 0 < u → u < p ^ e →
    ‖ζ ^ u - 1‖ = (p : ℝ) ^ (-(1 : ℝ) / ((p ^ (e - padicValNat p u)).totient : ℝ))

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.RootsOfUnityNorms
