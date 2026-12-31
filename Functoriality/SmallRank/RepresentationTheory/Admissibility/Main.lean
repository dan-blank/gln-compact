import Functoriality.SmallRank.RepresentationTheory.Admissibility.PolynomialIdentity
import Functoriality.SmallRank.HarmonicAnalysis.HarishChandraXi.LowerBound
open Set Filter Topology Function MeasureTheory Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis
open SymplecticTransfer WhittakerFunctionals AdelicSymplecticBasics HarishChandraAdmissibility
theorem xiLow (n : ℕ) : AutomorphicComparison.XiLow n := HarishChandraAdmissibility.xiLow n
def Adm (G : Type) [Group G] [TopologicalSpace G] (K : Subgroup G) : Prop := ∀ σ : URep G,
  (∀ [MeasurableSpace K] [BorelSpace K] (κ : Measure K), κ.IsHaarMeasure → ∀ e : K → ℂ, Continuous e →
    FiniteDimensional ℂ (Submodule.span ℂ (range fun p : K × K => fun k => e (p.1 * k * p.2))) →
    FiniteDimensional ℂ (Submodule.span ℂ (range fun v => ∫ k : K, e k • σ.ρ k v ∂κ))) ∧
  (∀ T : Submodule ℂ (K → ℂ), FiniteDimensional ℂ T → ∃ W : Submodule ℂ σ.E, FiniteDimensional ℂ W ∧
    ∀ v, (∀ y, (fun k : K => σ.co v y k) ∈ T) → v ∈ W) ∧
  ∀ u, σ.IsKFiniteVector K u → ∃ W : Submodule ℂ σ.E, FiniteDimensional ℂ W ∧
    ∀ c : σ.E →L[ℂ] σ.E, (∀ k ∈ K, ∀ x, c (σ.ρ k x) = σ.ρ k (c x)) → c u ∈ W
def Fix (G : Type) [Group G] [TopologicalSpace G] (K : Subgroup G) {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (ent : G → X) : Prop := ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G),
  μ.IsHaarMeasure → ∀ (σ : URep G) (I : Type) [Fintype I] (u : I → σ.E), (∀ i, σ.IsKFiniteVector K (u i)) →
  ∀ U ∈ 𝓝 (1 : G), ∃ (α : G → ℂ) (a : X → ℂ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a ∧ (∀ g, α g = a (ent g)) ∧
    HasCompactSupport α ∧ support α ⊆ U ∧ (∀ k ∈ K, ∀ g, α (k * g * k⁻¹) = α g) ∧
    ∀ i, ∫ g, α g • σ.ρ g (u i) ∂μ = u i
section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] {K : Subgroup G}
theorem adm_of (M : IwasawaMatrixGroup G K) : Adm G K := fun σ => ⟨fun κ _ e he h => by
    have : CompactSpace K := isCompact_iff_compactSpace.1 M.cpt
    have := M.emb.secondCountableTopology
    have := finiteDimensional_translateSpan ⟨e, he⟩ h
    have := finiteDimensional_range_compactOperator κ M σ ⟨e, he⟩
    exact Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (eOp κ σ ⟨e, he⟩).toLinearMap)
      (Submodule.span_le.2 (by rintro _ ⟨v, rfl⟩; exact ⟨v, rfl⟩)),
  fun T _ => exists_finiteDimensional_of_coefficient_mem M σ T, fun _ hu => exists_finiteDimensional_commutant_orbit M σ hu⟩
theorem fix_of (M : IwasawaMatrixGroup G K) {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (ent : G → X)
    (L : X → M.ι → M.ι → ℝ) (hL : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) L) (h : ∀ g, L (ent g) = fun i j => M.r g i j) :
    Fix G K ent := fun μ _ σ _ _ u hu _ hU =>
  let ⟨α, a, a1, a2, a3⟩ := exists_smooth_conjInvariant_fixing_kFinite μ M σ u hu hU
  ⟨α, a ∘ L, a1.comp hL, fun g => by rw [a2, Function.comp_apply, h], a3⟩
end
theorem HarishChandraAdmissibility.blk_smooth {W : Type} [Fintype W] [DecidableEq W] {ι : W → Type} [∀ w, Fintype (ι w)] :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun (x : ∀ w, ι w → ι w → ℝ) (i j : Σ w, ι w) =>
      blockDiagonal' (fun w => Matrix.of (x w)) i j := by
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
  simp only [blockDiagonal'_apply, of_apply]
  split_ifs
  · exact contDiff_pi.1 (contDiff_pi.1 (contDiff_pi.1 contDiff_id _) _) _
  · exact contDiff_const
variable (W : Type) [Fintype W]
open Classical in
theorem admissible_symplectic_real_pi (n : ℕ) : Adm (W → Sp n ℝ) (Subgroup.pi univ fun _ => Kre n) := adm_of (IwasawaMatrixGroup.pi fun _ => symplecticMatrixGroup n)
open Classical in
theorem fixed_symplectic_real_pi (n : ℕ) : Fix (W → Sp n ℝ) (Subgroup.pi univ fun _ => Kre n) fun g w i j => (g w).val i j :=
  fix_of (IwasawaMatrixGroup.pi fun _ => symplecticMatrixGroup n) _ _ blk_smooth fun _ => rfl
variable (ι : Type) [Fintype ι] [DecidableEq ι]
open Classical in
theorem fixing_testFunction_pi_GL : Fix (W → GL ι ℝ) (Subgroup.pi univ fun _ => RealOrthogonalSubgroup ι) fun g w i j => (g w).val i j :=
  fix_of (IwasawaMatrixGroup.pi fun _ => generalLinearMatrixGroup ι) _ _ blk_smooth fun _ => rfl
end LocalHarmonicAnalysis
