import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.IntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafWitness.Radii
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SupNorm

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

theorem actA_mem (σ : G) {n : ℕ} {x : S.Ainf} (hx : x ∈ S.A n ⊤) :
    ainfAction S σ x ∈ S.A n ⊤ := by
  have hle : S.A n ⊤ ≤ (S.A n ⊤).comap (ainfAction S σ).toRingHom := by
    refine Subring.closure_le.2 ?_
    rintro y ⟨a, ha, f, hf, rfl⟩
    show ainfAction S σ (S.mono a f) ∈ S.A n ⊤
    rw [ainfAction_mono₂]
    exact Subring.subset_closure ⟨S.act σ a, AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.act_mem_lat S σ ha, S.semilinearActPowerSeries σ f,
      AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.semilinearActPowerSeries_mem_restricted_top S σ hf, rfl⟩
  exact hle hx

theorem monoC_mem (n : ℕ) (c : Cp) : S.mono 0 (C c) ∈ S.A n ⊤ :=
  Subring.subset_closure ⟨0, (S.lat n).zero_mem, C c, AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.C_mem_restricted_top S c, rfl⟩

theorem mono_mem_A_of_mem_lat {n : ℕ} {a : padicRationalSpace p S.h} (ha : a ∈ S.lat n) {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) :
    S.mono a f ∈ S.A n ⊤ :=
  Subring.subset_closure ⟨a, ha, f, hf, rfl⟩

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
