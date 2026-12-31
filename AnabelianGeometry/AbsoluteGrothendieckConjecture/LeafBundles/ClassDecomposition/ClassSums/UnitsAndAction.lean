import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassSums.ChangeOfCentres

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem shiftedConnection_add_be_ua_smul (N : leafBundle S L Y) {r : ℝ} (hrad : r ∈ admissibleNormRadii Cp p)
    {a : padicRationalSpace p S.h} (ha : a ∈ S.lat 0) (hua : Y.ua a ∈ tateAlgebraEqualRadius Cp S.g r) (c : Cp)
    {w : Fin N.B.n → MvPowerSeries (Fin S.g) Cp} (hw : w ∈ idempotentBundleSections (N.B.e r) r) :
    shiftedConnection N.B (c + S.be a) (Y.ua a • w) = Y.ua a • shiftedConnection N.B c w := by
  unfold shiftedConnection
  rw [N.B.nabla_leibniz r hrad _ hua w hw, Y.leafDeriv_unit a ha, map_add, smul_sub, smul_smul, smul_smul,
    add_mul, add_smul, mul_comm (Y.ua a) (MvPowerSeries.C c)]
  abel

theorem shiftedConnection_iterate_add_be_ua_smul (N : leafBundle S L Y) {r : ℝ} (hrad : r ∈ admissibleNormRadii Cp p)
    {a : padicRationalSpace p S.h} (ha : a ∈ S.lat 0) (hua : Y.ua a ∈ tateAlgebraEqualRadius Cp S.g r) (c : Cp)
    {w : Fin N.B.n → MvPowerSeries (Fin S.g) Cp} (hw : w ∈ idempotentBundleSections (N.B.e r) r) (k : ℕ) :
    (shiftedConnection N.B (c + S.be a))^[k] (Y.ua a • w) = Y.ua a • (shiftedConnection N.B c)^[k] w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      shiftedConnection_add_be_ua_smul N hrad ha hua c (shiftedConnection_iterate_mem_sections N hrad c hw k)]

theorem sectionGrowthLe_add_be_ua_smul (N : leafBundle S L Y) {r : ℝ} (hrad : r ∈ admissibleNormRadii Cp p)
    {a : padicRationalSpace p S.h} (ha : a ∈ S.lat 0) (hua : Y.ua a ∈ tateAlgebraEqualRadius Cp S.g r) {c : Cp} {μ : ℝ}
    {w : Fin N.B.n → MvPowerSeries (Fin S.g) Cp} (hw : w ∈ idempotentBundleSections (N.B.e r) r)
    (hs : sectionGrowthLe N r c μ w) :
    Y.ua a • w ∈ idempotentBundleSections (N.B.e r) r ∧ sectionGrowthLe N r (c + S.be a) μ (Y.ua a • w) := by
  have hr := pos_of_mem_admissibleNormRadii (Fact.out : p.Prime).pos hrad
  refine ⟨sec_smul_mem hua hw, fun s hst => ?_⟩
  obtain ⟨K, hK⟩ := hs s hst
  refine ⟨polyradiusGaussNorm (fun _ : Fin S.g => r) (Y.ua a) * K, fun k => ?_⟩
  have hm := shiftedConnection_iterate_mem_sections N hrad c hw k
  show vectorGaussNorm r ((shiftedConnection N.B (c + S.be a))^[k] (Y.ua a • w)) ≤ _
  rw [shiftedConnection_iterate_add_be_ua_smul N hrad ha hua c hw k, mul_assoc]
  exact (vnorm_fsmul_le hr hua hm.1).trans
    (mul_le_mul_of_nonneg_left (hK k) (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg _ _))

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
