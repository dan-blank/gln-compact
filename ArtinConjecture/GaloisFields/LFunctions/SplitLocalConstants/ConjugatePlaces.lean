import Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import ArtinConjecture.GaloisFields.ClassFieldTheory.NormCharacter.AdelicAutomorphisms
import ArtinConjecture.GaloisFields.ClassFieldTheory.PadicAvatar.FiniteIdeleCharacters

open scoped Classical Topology
open NumberField IsDedekindDomain LocalCorrespondence ArtinGalois.AutZ
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SplitTateLocalConstantDuality
variable {K : Type} [Field K] [NumberField K]

def adeleSingle₂ (w : RamanujanSelberg.Pl K) (y : (lf w).K) : RamanujanSelberg.Ad K :=
  ((0, RestrictedProduct.single (fun u : RamanujanSelberg.Pl K => HeightOneSpectrum.adicCompletionIntegers K u) w y) : InfiniteAdeles₂ K × FiniteAdeles₇ K)

theorem locId_eq (w : RamanujanSelberg.Pl K) (y : (w.adicCompletion K)ˣ) :
    ((locId w y : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K) = 1 + adeleSingle₂ w ((y : w.adicCompletion K) - 1) := by
  unfold ArtinGalois.AutZ.locId
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_one]
  simp [RamanujanSelberg.finitePlaceEmbedding, RamanujanSelberg.emb, RamanujanSelberg.blockScalarDiagonal, adeleSingle₂]
  refine congrArg ((1 : RamanujanSelberg.Ad K) + ·) ?_
  show ((0 : InfiniteAdeles₂ K), RestrictedProduct.single (fun u : RamanujanSelberg.Pl K => u.adicCompletionIntegers K) w _) -
    ((0 : InfiniteAdeles₂ K), RestrictedProduct.single (fun u : RamanujanSelberg.Pl K => u.adicCompletionIntegers K) w _) = _
  exact Prod.ext (sub_self _) (RestrictedProduct.single_sub _ _ _ _).symm

end ArtinGaloisProofs.SplitTateLocalConstantDuality
