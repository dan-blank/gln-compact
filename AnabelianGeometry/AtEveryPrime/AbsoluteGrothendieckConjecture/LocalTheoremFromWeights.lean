import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.LocalTheorem.FromTowers
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.InertiaLocalTheorem.SectionOverOpenSubgroup

/-! The local theorem for closed surface groups on which Galois acts on the second homology by the cyclotomic character.
It is the case of the local theorem for an open part of inertia (`InertiaLocalTheorem.exists_open_section_isCurve_atEveryPrime`) in
which the whole group acts so. -/

namespace AbsoluteGrothendieck.LocalTheoremFromWeights₂
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂ AbsoluteGrothendieck.CharacterOnH2FromWeights AbsoluteGrothendieck.SurfaceGroupCrossedProduct
variable (p : ℕ) [Fact p.Prime]

theorem localTheoremNonsplitExtension_holds₂_atEveryPrime : LocalTheoremForExtensionAtEveryPrime p := by
  intro hp Γ E _ _ _ _ _ _ π g a b hΓ hπ hsurj hP hS
  refine ⟨fun ⟨hH, hWE, hNS⟩ => ?_, fun h => ?_⟩
  · obtain ⟨G3, ρ3, h1, h2⟩ := InertiaLocalTheorem.exists_open_section_isCurve_atEveryPrime hp
      ⟨hΓ, hπ, hsurj, hP, hS, ⟨⊤, isOpen_univ, fun e _ _ => hH e⟩, hWE⟩ hNS
    exact nonsplit_descent_holds_atEveryPrime p hp Γ E π g G3 ρ3 hΓ hπ hsurj hP hS.1 h1 h2
  · obtain ⟨hH, hWE, -, hNS⟩ := localConverseProPExtension_holds_atEveryPrime p hp Γ E π g a b hΓ hπ hsurj hP hS h
    exact ⟨hH, hWE, hNS⟩

end AbsoluteGrothendieck.LocalTheoremFromWeights₂
