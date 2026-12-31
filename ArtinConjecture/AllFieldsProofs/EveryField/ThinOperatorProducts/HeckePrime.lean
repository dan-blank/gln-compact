import ArtinConjecture.AllFields.EveryField.Compressions.FlatRibbon
import ArtinConjecture.AllFieldsProofs.EveryField.RibbonSmoothness.UniversalSolutionMap
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.Rat
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
open scoped Classical TensorProduct
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b m : ℕ} {S : D.K.Lev}

namespace Ctx
variable {X : Ctx W A}

abbrev _root_.ArtinAllFieldsProofs.ThinOperatorProduct.HeckePrimeUnderPlainImage (X' : Ctx W A) (n' b' : ℕ) (S' : D.K.Lev) : Ideal (𝕋 (OO W) D.K n') :=
  (X'.PlainLocus n' b' S').comap (plainDataHom (OO W) D n')
open ArtinAllFieldsProofs.ThinOperatorProduct in
instance _root_.ArtinAllFieldsProofs.ThinOperatorProduct.heckePrime_isPrime [(X.PlainLocus n b S).IsPrime] : (HeckePrimeUnderPlainImage X n b S).IsPrime := Ideal.comap_isPrime _ _

open ArtinAllFieldsProofs.ThinOperatorProduct

end Ctx
end ArtinAllFields.EF.Rat
