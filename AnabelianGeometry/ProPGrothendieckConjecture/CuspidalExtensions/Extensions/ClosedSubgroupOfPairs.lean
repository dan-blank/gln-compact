import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Extensions.FixedSectionBoundary
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.ConjugationOnKernel

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {Q F B E W : Type} [Group Q] [TopologicalSpace Q] [Group F] [TopologicalSpace F]
  [Group B] [TopologicalSpace B] [Group E] [TopologicalSpace E] {χ : B →* ℤ_[p]ˣ}
  {la : Q →* ℤ_[p]ˣ} {ac : Q →* MulAut F} (Γ : MeasureFilteredGroup₂ la ac) (M : Mx χ g n F E)
theorem sectionCongr_one {s s' : F →* Q} (hs : isInnerSection la ac s) (hs' : isInnerSection la ac s') : sectionCongr Γ 1 s s' := fun f =>
  mem_filtration_one_iff.2 ⟨by simp [hs.2.1, hs'.2.1], by simp [hs.2.2, hs'.2.2]⟩
end ProPGrothendieck.CuspidalExtension
