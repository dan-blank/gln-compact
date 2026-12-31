import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CompleteFibre

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower
section
variable (p : ℕ) [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {F : IntermediateField K Ω}
  (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)) {g : ℕ} (a b : Fin g → Q)
def ActsCyclotomicallyOnSecondHomology : Prop := ∀ (e : E) (c : Q → Q), (∀ x, j (c x) = e * j x * e⁻¹) → ∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m →
  om p (c ∘ a) (c ∘ b) l m = (cyclotomicCharacter Ω p (π e).toRingEquiv : ℤ_[p]ˣ) * om p a b l m
end
end ProPGrothendieck.SurfaceActionLimitTower
