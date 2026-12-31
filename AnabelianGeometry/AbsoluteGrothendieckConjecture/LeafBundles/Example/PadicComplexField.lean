import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.GaloisData

namespace AbsoluteGrothendieck.LeafBundles.LeafBundleExample

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem complexPadic_norm_prime : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p, norm_algebraMap', Padic.norm_p]

end

end AbsoluteGrothendieck.LeafBundles.LeafBundleExample
