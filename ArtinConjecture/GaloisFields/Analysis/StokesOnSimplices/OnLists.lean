import ArtinConjecture.GaloisFields.Statements.DeRhamDuality.DeRhamOnLists
import ArtinConjecture.GaloisFields.Analysis.StokesOnSimplices.GeneralForms
import ArtinConjecture.GaloisFields.HeckeAlgebras.CohomologicalEigenvalue.HeckeTerms
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.StokesOnLists
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.StraightSimplexDeRham ArtinSoluble ArtinSoluble.L.Op
open ArtinSoluble.Z.K (cob)
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N} {dual : Bool} {n : ℕ}

theorem integ {η : X.ValuedDifferentialForm n} (hs : ∀ a, ContDiffOn ℝ ∞ (η · a) X.cone) (a : FiniteAdelicGeneralLinear₂ K N) (y : Fin (n + 1) → X.H)
    (hy : ∀ i, y i ∈ X.cone) (w : Fin n → X.H) : IntegrableOn (fun t => η (X.pt y t) a w) (Setup.simp n) :=
  ((continuous_eval_const w).comp_continuousOn ((hs a).continuousOn.comp
    (ArtinGaloisProofs.DeRhamCocycleStokes.pt_cont X y).continuousOn fun _ ht => ArtinGaloisProofs.DeRhamCocycleStokes.pt_mem X hy ht)).integrableOn_compact
      (ArtinGaloisProofs.DeRhamCocycleStokes.simp_compact n)

theorem dRv_act {η : X.ValuedDifferentialForm n} (hη : IsSmoothInvariantForm X dual η) (g : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N) (y : Fin (n + 1) → X.H)
    (hy : ∀ i, y i ∈ X.cone) :
    X.straightSimplexDeRhamMap η (iK K N g * a) (fun i => X.act g (y i)) = X.ρ dual g *ᵥ X.straightSimplexDeRhamMap η a y := by
  let L : (X.δ → ℂ) →L[ℂ] (X.δ → ℂ) := LinearMap.toContinuousLinearMap (X.ρ dual g).mulVecLin
  show _ = L (∫ t in Setup.simp n, η (X.pt y t) a (fun i => y i.succ - y 0))
  rw [← L.integral_comp_comm (integ hη.smooth a y hy _)]
  refine setIntegral_congr_fun (ArtinGaloisProofs.DeRhamCocycleStokes.simp_meas n) fun t ht => ?_
  show η (X.pt (fun i => X.act g (y i)) t) (iK K N g * a) (fun i => X.act g (y i.succ) - X.act g (y 0)) = _
  rw [ArtinGaloisProofs.HeckeTermCochains.pt_act, show (fun i : Fin n => X.act g (y i.succ) - X.act g (y 0)) =
    fun i => X.act g (y i.succ - y 0) from funext fun i => ((ArtinGaloisProofs.HeckeTermCochains.hermitianActionLinearMap X g).map_sub _ _).symm]
  exact hη.eqv g _ (ArtinGaloisProofs.DeRhamCocycleStokes.pt_mem X hy ht) a _

theorem dRγ_map {η : X.ValuedDifferentialForm n} (hη : IsSmoothInvariantForm X dual η) (g : GL (Fin N) K) (s : List (GL (Fin N) K)) (a : FiniteAdelicGeneralLinear₂ K N) :
    dRγ X η (s.map (g * ·)) (iK K N g * a) = X.ρ dual g *ᵥ dRγ X η s a := by
  unfold dRγ
  by_cases h : s.length = n + 1
  · rw [dif_pos h, dif_pos (by simpa using h), ← dRv_act hη g a _ fun i => ArtinGaloisProofs.HeckeTermCochains.ptγ_mem X _]
    congr 1
    funext i
    simp [ArtinGaloisProofs.HeckeTermCochains.ptγ_mul]
  · rw [dif_neg h, dif_neg (by simpa using h), mulVec_zero]

theorem dRγ_lev {η : X.ValuedDifferentialForm n} (hη : IsSmoothInvariantForm X dual η) {u : FiniteAdelicGeneralLinear₂ K N} (hu : u ∈ X.U) (s : List (GL (Fin N) K))
    (a : FiniteAdelicGeneralLinear₂ K N) : dRγ X η s (a * u) = dRγ X η s a := by
  unfold dRγ
  by_cases h : s.length = n + 1
  · rw [dif_pos h, dif_pos h]
    refine setIntegral_congr_fun (ArtinGaloisProofs.DeRhamCocycleStokes.simp_meas n) fun t ht => ?_
    simp only [hη.lev u hu _ (ArtinGaloisProofs.DeRhamCocycleStokes.pt_mem X (fun i => ArtinGaloisProofs.HeckeTermCochains.ptγ_mem X _) ht)]
  · rw [dif_neg h, dif_neg h]

theorem dRγ_ofFn (η : X.ValuedDifferentialForm n) (v : Fin (n + 1) → GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N) :
    dRγ X η (List.ofFn v) a = X.straightSimplexDeRhamMap η a (fun i => ptγ X (v i)) := by
  unfold dRγ
  rw [dif_pos (List.length_ofFn)]
  congr 1
  funext i
  simp [-List.ofFn_succ]

variable {E : Type} [Fintype E] [DecidableEq E] {e : E ≃ (K →+* ℂ)} {Φ : Finset E} {𝒱 : ArtinSoluble.L.Loc.Weight N}
  {k : E → ℤ} {eq : X.δ ≃ (E → 𝒱.d)}

end ArtinGaloisProofs.StokesOnLists
