import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.CohomologyCoordinates
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.GoodLineRows
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part05
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.DoubleZero.Main
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.ExponentialGerms.Main
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.TangentLines.Conclusion

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion ProPGrothendieck.MarkedLine AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {P R : Type} [Group P] [TopologicalSpace P] [Group R] [TopologicalSpace R] (Z : Cu X R) (B : Cu X P)
def killsInertia₂ (l : P → ℂ_[p]) : Prop := ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → ∀ γ ∈ B.J, γ • V = V → l (B.π γ) = 0
def isCompleteCurveAbove : Prop := Z.J ≤ B.J ∧ ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → (killsInertia₂ B l → ∃ l', NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l' ∧ ∀ g ∈ Z.J, l' (Z.π g) = l (B.π g)) ∧ ((∀ g ∈ Z.J, l (B.π g) = 0) → l = 0)
variable {Z B}
theorem mem_J_and_proj_eq_of_agree {M : IntermediateField (Qb p) X.Ω} {k : ProPGrothendieck.Ge M →* P} (J : B.J = X.PointwiseFixingSubgroup M) (i : InducesGroupMap B.J B.π .refl k) (u : ProPGrothendieck.Ge M) {g : X.Au} (e : ∀ z, g z = u.1 z) : g ∈ B.J ∧ B.π g = k u := by
  have m : g ∈ B.J := J ▸ mem_Fx_iff_forall_apply_eq.2 fun x o => (e x).trans (u.1.commutes ⟨x, o⟩)
  obtain ⟨v, a, b⟩ := i g m
  exact ⟨m, b.symm.trans (congrArg k (Subtype.ext (AlgEquiv.ext fun z => (a z).symm.trans (e z))))⟩
theorem isCompleteCurveAbove_of_le [T2Space R] {M L : IntermediateField (Qb p) X.Ω} {C} {k : ProPGrothendieck.Ge M →* P} {k' : ProPGrothendieck.Ge L →* R} (G : IsProPCurveGroup p C k) (J : B.J = X.PointwiseFixingSubgroup M) (i : InducesGroupMap B.J B.π .refl k)
    (G' : IsProPCurveGroup p ∅ k') (J' : Z.J = X.PointwiseFixingSubgroup L) (i' : InducesGroupMap Z.J Z.π .refl k') (le : M ≤ L) : isCompleteCurveAbove Z B := by
  have := G.1.2.2.2.1
  have := G'.1.2.2.2.1
  have := compactSpace_Ge L
  have := isGalois_of_isAlgClosed_of_charZero M
  refine ⟨J ▸ J' ▸ Fx_le_Fx_of_subset le, fun l z => ?_⟩
  let φ : P →* Multiplicative ℂ_[p] := .mk' (fun v => .ofAdd (l v)) fun a b => trivial_cocycle_map_mul z trivial trivial
  have cl : Continuous l := continuousOn_univ.1 z.2.1
  refine ⟨fun un => ?_, fun o => funext (G.2.2.1.forall.2 fun u => ?_)⟩
  · obtain ⟨ρ, ρc, hρ, -⟩ := AbsoluteGenusZero.exists_continuous_inclusion_geometricGroup le
    obtain ⟨q, qc, hq⟩ := CurveSurfaceGroup.as_lift k' ((φ.comp k).comp ρ) G'.2.1 G'.2.2.1 ((cl.comp G.2.1).comp ρc) fun γ o => by_contra fun n => by
      obtain ⟨U, u1, u2, u3, u4⟩ := AbsoluteGenusZero.exists_open_normal_subgroup_norm_lt (l := fun γ => l (k (ρ γ))) ((cl.comp G.2.1).comp ρc) (fun a b => by rw [map_mul, map_mul, trivial_cocycle_map_mul z trivial trivial])
        (norm_pos_iff.2 (show l (k (ρ γ)) ≠ 0 from n))
      refine lt_irrefl _ ((u4 γ).1 (Subgroup.mem_sInf.1 (G'.2.2.2.le o) U ⟨u1, u2, u3, fun V v _ s hs => (u4 s).2 ?_⟩))
      obtain ⟨a, b⟩ := mem_J_and_proj_eq_of_agree J i (ρ s) (g := restrictScalarsAut₂ s) fun y => (hρ s y).symm
      rw [← b, un V (Pl_Qb_iff_Pl_padic.1 v) _ a (smul_valuationSubring_eq_iff₂.2 fun y => ((inertia_iff_decomposition (Pl_Qb_iff_Pl_padic.1 v) s.1).1 hs y).symm), norm_zero]
      exact norm_pos_iff.2 n
    refine ⟨fun x => (q x).toAdd, ⟨continuousOn_const, Continuous.continuousOn qc, rfl, fun a _ b _ => by simp⟩, fun g m => ?_⟩
    obtain ⟨v, a, b⟩ := i' g m
    rw [← b, (mem_J_and_proj_eq_of_agree J i (ρ v) fun y => (a y).trans (hρ v y).symm).2]
    exact congrArg Multiplicative.toAdd (hq v)
  · obtain ⟨S, fS, hS⟩ := homomorphismSpace_gm_of_rc Z.mp.rc
    let U := fixingSubgroup (X.Ω ≃ₐ[M] X.Ω) S
    have : Finite (_ ⧸ U) := U.quotient_finite_of_isOpen (U.isOpen_of_mem_nhds (g := 1) (mem_of_superset ((eventually_all_finite fS).2 fun y _ =>
      (stabilizer_isOpen_of_isIntegral (K := M) y).mem_nhds (Subgroup.one_mem _)) fun e he => (mem_fixingSubgroup_iff _).2 he))
    obtain ⟨n, n0, -, m⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.index_ne_zero_of_finite (H := U)) u.1
    have := o (restrictScalarsAut₂ (u ^ n)) (hS _ (mem_Fx_iff_forall_apply_eq.2 fun y a => a.elim ((mem_fixingSubgroup_iff _).1 m y) (by
      rintro ⟨c, rfl⟩; exact (u ^ n).1.commutes (algebraMap _ M c))))
    rw [(mem_J_and_proj_eq_of_agree J i (u ^ n) fun _ => rfl).2, map_pow] at this
    have e : n • l (k u) = 0 := (congrArg Multiplicative.toAdd (map_pow φ (k u) n)).symm.trans this
    exact (smul_eq_zero.1 e).resolve_left n0.ne'
end ProPGrothendieck.HyperbolicCurves
end

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion ProPGrothendieck.MarkedLine AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem exists_isProPCurveGroup_empty {M : IntermediateField (Qb p) X.Ω} (c : Cv M ∅) : ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q) (_ : T2Space Q) (k : ProPGrothendieck.Ge M →* Q), IsProPCurveGroup p ∅ k := by
  have : (MaxProPUnramifiedKernel M ∅ p).Normal := ⟨fun n m g => Subgroup.mem_sInf.2 fun U u => u.1.conj_mem n (Subgroup.mem_sInf.1 m U u) g⟩
  have : IsClosed (MaxProPUnramifiedKernel M ∅ p : Set (ProPGrothendieck.Ge M)) := by
    rw [MaxProPUnramifiedKernel, Subgroup.coe_sInf]
    exact isClosed_biInter fun U u => U.isClosed_of_isOpen u.2.1
  exact ⟨ProPGrothendieck.Ge M ⧸ MaxProPUnramifiedKernel M ∅ p, _, _, inferInstance, inferInstance, QuotientGroup.mk' _, c, QuotientGroup.continuous_mk, QuotientGroup.mk'_surjective _, QuotientGroup.ker_mk' _⟩
end ProPGrothendieck.HyperbolicCurves
