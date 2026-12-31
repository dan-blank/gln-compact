import ArtinConjecture.AllFields.GammaSpaces.TwistedChains.Projection
import ArtinConjecture.AllFields.GammaSpaces.TwistedChains.BarResolution
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

variable (p : ℕ) [Fact p.Prime] (κ : Type) [Field κ] [CharP κ p] [PerfectRing κ p] (I : Type) [SmallCategory I]

theorem exists_twistUnit : ∃ (U : D κ I ⥤ D (ZMod p) (I × SingleObj κˣ)) (_ : U.CommShift ℤ)
    (η : chD (ZMod p) (I × SingleObj κˣ) ⟶ (diagramTwistedChains (Units.coeHom κ) I ⋙ complexToDerived κ I) ⋙ U), U.IsTriangulated ∧
    (∀ (X : KSp κ I) (T : D κ I), Function.Bijective fun g : (diagramTwistedChains (Units.coeHom κ) I ⋙ complexToDerived κ I).obj X ⟶ T => η.app X ≫ U.map g) ∧
    ∀ Y : KSp κ I, IsMod p Y → IsIso (η.app Y) := by
  have e : chD (ZMod p) (I × SingleObj κˣ) = each _ (ch (ZMod p)) ⋙ complexToDerived _ _ := by
    unfold chD toD ch
    generalize stableSimplicialChains (ZMod p) = F, complexToDerived (ZMod p) (I × SingleObj κˣ) = G
    rfl
  rw [e]
  unfold diagramTwistedChains
  obtain ⟨U, c, η, t, h, k⟩ := (Twist.twistedChainsMk (ZMod.castHom (dvd_refl p) κ) (Units.coeHom κ)).exists_unit (I := I) (Twist.exists_projective _)
    (Twist.faithful_coe κ) (Twist.isPermutation_chains _)
  exact ⟨U, c, η, t, h, fun Y hY => k Y (Twist.of_isMod hY _)⟩

end ArtinAllFields.GammaSpaceModel
