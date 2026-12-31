import AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.Basic
namespace AbsoluteGrothendieck.LocalSteinbergForms.SteinbergSymbolBasics
noncomputable section
variable {p : ℕ} [Fact p.Prime]
theorem norm_prime_intermediateField_eq_inv (E : IntermediateField ℚ_[p] (PadicAlgCl p)) : ‖(p : E)‖ = (p : ℝ)⁻¹ := by
  have h : ‖(p : E)‖ = ‖algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p])‖ := by
    have h1 : (((p : ℕ) : E) : PadicAlgCl p) = p := map_natCast E.val p
    rw [map_natCast, ← h1]; rfl
  rw [h, norm_algebraMap', Padic.norm_p]
end
end AbsoluteGrothendieck.LocalSteinbergForms.SteinbergSymbolBasics
