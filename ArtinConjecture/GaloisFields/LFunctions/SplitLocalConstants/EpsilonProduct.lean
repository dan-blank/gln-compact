import ArtinConjecture.GaloisFields.LFunctions.SplitLocalConstants.AdelicCharacterNontrivial
import ArtinConjecture.GaloisFields.LFunctions.SplitLocalConstants.WeilDeligneDuality
import ArtinConjecture.GaloisFields.LFunctions.EpsilonGammaBounds.UnramifiedTwist
import ArtinConjecture.GaloisFields.LFunctions.LocalComparison.RamifiedTwists
import ArtinConjecture.GaloisFields.Assembly.MainTheorems.LocalUniquenessLemmas
import ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.FiniteComponents
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped Classical Topology Matrix
open NumberField IsDedekindDomain LocalCorrespondence LocalCorrespondence.LF ArtinGalois.AutZ
noncomputable section
namespace ArtinGaloisProofs.SplitTateLocalConstantDuality
variable {K : Type} [Field K] [NumberField K]

theorem scalar_gl_one_mul {A : Type} [CommRing A] (y z : Aˣ) : (RamanujanSelberg.blockScalarDiagonal 1 (y * z) : GL (Fin 1) A) = RamanujanSelberg.blockScalarDiagonal 1 y * RamanujanSelberg.blockScalarDiagonal 1 z := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [RamanujanSelberg.blockScalarDiagonal]

theorem locId_mul (w : RamanujanSelberg.Pl K) (y z : (w.adicCompletion K)ˣ) : locId w (y * z) = locId w y * locId w z := by
  unfold ArtinGalois.AutZ.locId
  rw [scalar_gl_one_mul, map_mul, map_mul]

def heckeCharacterLocalComponent (β : HeckeCharacter₂ K) (w : RamanujanSelberg.Pl K) : (lf w).Kˣ →* ℂˣ :=
  MonoidHom.mk' (fun y => β.χ (locId w y)) fun y z => by rw [locId_mul, map_mul]

theorem continuous_adeleSingle₂ (w : RamanujanSelberg.Pl K) : Continuous fun y : (lf w).K => adeleSingle₂ w y := by
  simp only [adeleSingle_eq_update]
  exact Continuous.prodMk continuous_const (AutomorphicRepresentationsGL.continuous_update_finiteAdele w (zero_mem _))

theorem continuous_heckeCharacterLocalComponent (β : HeckeCharacter₂ K) (w : RamanujanSelberg.Pl K) : Continuous (heckeCharacterLocalComponent β w) := by
  show Continuous (β.χ ∘ locId w)
  refine β.cont.comp (Units.continuous_iff.2 ⟨?_, ?_⟩)
  · show Continuous fun y => ((locId w y : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K)
    simp only [locId_eq]
    exact continuous_const.add ((continuous_adeleSingle₂ w).comp (Units.continuous_val.sub continuous_const))
  · show Continuous fun y => (((locId w y)⁻¹ : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K)
    have e : ∀ y, (locId w y)⁻¹ = locId w y⁻¹ := fun y => (map_inv (MonoidHom.mk' (locId w) (locId_mul w)) y).symm
    simp only [e, locId_eq]
    exact continuous_const.add ((continuous_adeleSingle₂ w).comp (Units.continuous_coe_inv.sub continuous_const))

variable {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec}

end ArtinGaloisProofs.SplitTateLocalConstantDuality
