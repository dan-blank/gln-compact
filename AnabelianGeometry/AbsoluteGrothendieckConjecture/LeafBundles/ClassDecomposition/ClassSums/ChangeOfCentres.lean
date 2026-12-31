import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassSums.GrowthBasic
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassProjectors.Lattice

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem congrModDisc_comm_of {μ : ℝ} {x y : Cp} (h : congrModDisc S μ x y) : congrModDisc S μ y x := by
  obtain ⟨a, ha, hle⟩ := h
  refine ⟨0 - a, sub_mem_leafClassLattice S 0 (zero_mem_leafClassLattice S) a ha, ?_⟩
  rw [show y - x - (0 - a) = -(x - y - a) by ring, norm_neg]
  exact hle

theorem congrModDisc_trans_of {μ : ℝ} {x y z : Cp} (h1 : congrModDisc S μ x y)
    (h2 : congrModDisc S μ y z) : congrModDisc S μ x z := by
  obtain ⟨a, ha, h1⟩ := h1
  obtain ⟨b, hb, h2⟩ := h2
  have hnb : 0 - b ∈ leafClassLattice S := sub_mem_leafClassLattice S 0 (zero_mem_leafClassLattice S) b hb
  refine ⟨a - (0 - b), sub_mem_leafClassLattice S a ha _ hnb, ?_⟩
  rw [show x - z - (a - (0 - b)) = (x - y - a) + (y - z - b) by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)

theorem chiTwistedAction_sub_chiTwistedAction (σ : G) (a b : Cp) :
    chiTwistedAction S σ a - chiTwistedAction S σ b = chiTwistedAction S σ (a - b) := by
  unfold chiTwistedAction
  rw [smul_sub, mul_sub]

theorem norm_chiTwistedAction (σ : G) (y : Cp) : ‖chiTwistedAction S σ y‖ = ‖y‖ := by
  unfold chiTwistedAction
  rw [norm_mul, S.isom, AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.tateToGaussCompletion_unit S, one_mul]

theorem dot_inv (σ : G) (y : Cp) : chiTwistedAction S σ⁻¹ (chiTwistedAction S σ y) = y := by
  unfold chiTwistedAction
  rw [smul_mul', AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.smul_iota₂, inv_smul_smul, ← mul_assoc, ← map_mul,
    ← Units.val_mul, map_inv, inv_mul_cancel, Units.val_one, map_one, one_mul]

theorem near_dot (σ : G) {μ : ℝ} {c x : Cp} (h : congrModDisc S μ c x) :
    congrModDisc S μ (chiTwistedAction S σ c) (chiTwistedAction S σ x) := by
  obtain ⟨a, ha, hle⟩ := h
  refine ⟨chiTwistedAction S σ a, chiTwistedAction_mem_leafClassLattice S σ a ha, ?_⟩
  rw [chiTwistedAction_sub_chiTwistedAction, chiTwistedAction_sub_chiTwistedAction, norm_chiTwistedAction]
  exact hle

theorem near_dot_iff (σ : G) {μ : ℝ} {c x : Cp} :
    congrModDisc S μ (chiTwistedAction S σ c) (chiTwistedAction S σ x) ↔ congrModDisc S μ c x := by
  refine ⟨fun h => ?_, near_dot σ⟩
  have := near_dot σ⁻¹ h
  rwa [dot_inv, dot_inv] at this

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
