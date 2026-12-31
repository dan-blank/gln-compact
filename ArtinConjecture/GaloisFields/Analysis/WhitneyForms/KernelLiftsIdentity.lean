import ArtinConjecture.GaloisFields.Analysis.WhitneyForms.KernelChainMap
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.WhitneyFormSplit
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.StraightSimplexDeRham ArtinGalois.WhitneyFormsOnLists ArtinSoluble ArtinSoluble.L.Op

theorem isIdentityLiftKernel_kern {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N}
    {Wh : (GL (Fin N) K → X.H → ℝ) → ∀ n : ℕ, (Fin (n + 1) → GL (Fin N) K) → X.H → X.H [⋀^Fin n]→L[ℝ] ℝ}
    {φ : GL (Fin N) K → X.H → FiniteAdelicGeneralLinear₂ K N → ℝ} (hO : IsWhitneyFormSystem Wh φ) (hP : EquivariantPartitionOfUnity₂ X φ) : IsIdentityLiftKernel X.U (kern Wh φ) where
  fin s a := kern_fin hO hP s a
  len s t a h := kern_len h
  inv γ s t a := kern_inv hO hP γ s t a
  lev u hu s t a := kern_lev hP hu s t a
  aug x a := kern_aug hO hP x a
  chain δ _ _ θ h0 := kern_chain hO hP δ θ h0

end ArtinGaloisProofs.WhitneyFormSplit
