import Functoriality.SmallRank.AutomorphicForms.FlathSymplectic.Lemmas
import Functoriality.SmallRank.AutomorphicForms.FlathGeneralLinear.RestrictedProductLemma
import Functoriality.SmallRank.Adeles.ReductionTheory.SymplecticFiniteVolume
import Functoriality.SmallRank.AutomorphicForms.CuspFormDecay.GeneralLinear
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.SplitCentre02
import Functoriality.SmallRank.Statements.MaassForms.GL2Hypotheses
section
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal InnerProductSpace TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.RestrictedProductFlath
open SymplecticTransfer AdelicSymplecticBasics
open EisensteinContinuation.N ContinuousLinearMap HeckeIntegralRelation
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
variable [Nonempty ι]
instance (m : GeneralLinearMeasureData F S0 ι) : m.μ.IsHaarMeasure := m.haar
instance (m : GeneralLinearMeasureData F S0 ι) : m.μ.IsMulRightInvariant := unimodL m
variable {m : GeneralLinearMeasureData F S0 ι} {σ : Submodule ℂ (G1 F S0 ι → ℂ)}
end
end LocalHarmonicAnalysis.RestrictedProductFlath
end
end
section
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal InnerProductSpace TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.RestrictedProductFlath
open SymplecticTransfer AdelicSymplecticBasics
open EisensteinContinuation.N ContinuousLinearMap HeckeIntegralRelation
section
variable {I : Type} [Fintype I] [DecidableEq I] {Hs : I → Type} [∀ i, Group (Hs i)] [∀ i, TopologicalSpace (Hs i)]
  {π : ∀ i, URep (Hs i)} {B : UnitaryContinuousRep (∀ i, Hs i)} {m : MultilinearMap ℂ (fun i => (π i).E) B.E}
  {G1 G2 : I → Type} [∀ i, Group (G1 i)] [∀ i, TopologicalSpace (G1 i)] [∀ i, Group (G2 i)]
  [∀ i, TopologicalSpace (G2 i)] [∀ i, IsTopologicalGroup (G2 i)] {j1 : ∀ i, G1 i →* Hs i} {j2 : ∀ i, G2 i →* Hs i}
theorem IsHilbertTensorProduct.fin2 (h : IsHilbertTensorProduct π B m) {f : ∀ i, Gen2 (j1 i) (j2 i)} (lg : ∀ i, HasCompactOpenSubgroupBasis (G2 i)) {Y : I → Type}
    [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)] (τ : ∀ i, Representation ℂ (G2 i) (Y i))
    (P : ∀ i, ∃ E ip, FlathSmoothTensorDecomposition (f i) (ur (π i)) E ip ∧ AreIsomorphicRepresentations (τ i) (UnitaryMultiplicityRepresentation (f i) E (ur (π i)))) {x : B.E} (hx : x ≠ 0)
    (s : x ∈ OpenFixedVectors B (piJ j2)) : ∃ q : B.E →ₗ[ℂ] ⨂[ℂ] i, Y i, q x ≠ 0 ∧ ∀ x' ∈ OpenFixedVectors B (piJ j2), ∀ l,
      q (B.ρ (piJ j2 l) x') = PiTensorProduct.map (fun i => τ i (l i)) (q x') := by
  choose E ip P e he using P
  obtain ⟨q0, q1, q2⟩ := h.fin lg P (x := ⟨x, s⟩) fun z => hx (congrArg Subtype.val z)
  let c := PiTensorProduct.congr e
  obtain ⟨q, hq⟩ := LinearMap.exists_extend (c.symm.toLinearMap ∘ₗ q0)
  have hq' : ∀ x : OpenFixedVectors B (piJ j2), q x.1 = c.symm (q0 x) := LinearMap.congr_fun hq
  refine ⟨q, fun z => q1 ?_, fun x' s' l => ?_⟩
  · rw [hq' ⟨x, s⟩] at z
    exact c.symm.injective (z.trans c.symm.map_zero.symm)
  · rw [hq' ⟨x', s'⟩]
    refine (hq' (SmoothVectorRep _ _ l ⟨x', s'⟩)).trans (c.injective ?_)
    rw [q2, c.apply_symm_apply]
    obtain ⟨t, ht⟩ := c.surjective (q0 ⟨x', s'⟩)
    rw [← ht, c.symm_apply_apply]
    clear ht
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r y => simp [c, he]
    | add a b p q => simp only [map_add, p, q]
end
theorem central {H : Type} [Group H] [TopologicalSpace H] (B : URep H) (y) (hy : y ∈ Subgroup.center H) :
    ∃ c : ℂ, ∀ x, B.ρ y x = c • x := WhittakerFunctionals.schur_op B ((ur B).L y) fun g x => by
  show (ur B).ρ y ((ur B).ρ g x) = (ur B).ρ g ((ur B).ρ y x)
  rw [← UnitaryContinuousRep.mul, ← UnitaryContinuousRep.mul, Subgroup.mem_center_iff.1 hy g]
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
end LocalHarmonicAnalysis.RestrictedProductFlath
end
end
