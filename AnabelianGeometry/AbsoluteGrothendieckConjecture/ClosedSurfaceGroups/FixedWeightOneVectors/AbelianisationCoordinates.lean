import AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.WeightDecompositionBounds.Saturation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.FoxCalculus.DenseGenerators
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CuspFormNondegeneracy.HeisenbergMaps
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProjectionFormula.PerfectForm

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.Hi
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.DeterminantFactorization AbsoluteGrothendieck.DeterminantFactorization.Hi
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}

theorem hc_ioc : Continuous (padicIntToComplexPadic p) := (AddMonoidHomClass.isometry_of_norm (rankOneBaseCp p).ι
    (AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds.norm_padicIntToComplexPadic p)).continuous

theorem hc_rep (hP : ProP p F) (hS : Surf p (⊤ : Subgroup F)) {V : Subgroup F} (hV : IsOpen (V : Set F)) :
    ∃ (h : ℕ) (a : Fin h → V) (π : Fin h → F → ℤ_[p]), (∀ i, IsHom p V (π i)) ∧
      ∀ ψ : V → ℂ_[p], ψ ∈ ContinuousPadicComplexHoms p V → ∀ v : V, ψ v = ∑ i, padicIntToComplexPadic p (π i v) * ψ (a i) := by
  classical
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hV).isCompact
  obtain ⟨g, a, b, hs⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hP hS V hV
  obtain ⟨π, hπ, hπe⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂.exists_dual_homs_surfaceGenerators p hs
  refine ⟨g + g, fun i => Sum.elim a b (finSumFinEquiv.symm i), fun i => π (finSumFinEquiv.symm i),
    fun i => hπ _, fun ψ hψ v => ?_⟩
  rw [Equiv.sum_comp finSumFinEquiv.symm fun j => padicIntToComplexPadic p (π j v) * ψ (Sum.elim a b j)]
  let f : V →* Multiplicative ℂ_[p] := MonoidHom.mk' (fun v => Multiplicative.ofAdd (ψ v)) fun u v => by
    rw [hψ.2]; rfl
  let f' : V →* Multiplicative ℂ_[p] :=
    MonoidHom.mk' (fun v => Multiplicative.ofAdd (∑ j, padicIntToComplexPadic p (π j v) * ψ (Sum.elim a b j))) fun u v => by
      rw [← ofAdd_add]
      simp only [Subgroup.coe_mul, (hπ _).2 _ u.2 _ v.2, padicIntToComplexPadic, map_add, add_mul, Finset.sum_add_distrib]
  have gen : ∀ k, Sum.elim a b k ∈ f.eqLocus f' := fun k => by
    show Multiplicative.ofAdd (ψ _) = Multiplicative.ofAdd (∑ j, padicIntToComplexPadic p (π j _) * ψ (Sum.elim a b j))
    simp only [hπe]
    rw [Finset.sum_eq_single k] <;> simp +contextual [padicIntToComplexPadic, eq_comm]
  have := AbsoluteGrothendieck.UniformWeights.HasFoxDerivativePresentation.eq_top_of_isClosed_of_surface_generators_mem p (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hP hV) (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.BetaCaseModular.surf_top p V a b hs) (f.eqLocus f')
    (isClosed_eq (f := fun v : V => ψ v) (g := fun v : V => ∑ j, padicIntToComplexPadic p (π j v) * ψ (Sum.elim a b j)) hψ.1
      (continuous_finsetSum _ fun j _ => (hc_ioc.comp (hπ j).1.restrict).mul continuous_const))
    (fun j => gen (.inl j)) fun j => gen (.inr j)
  exact (this ▸ Subgroup.mem_top v : v ∈ f.eqLocus f')

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.Hi
