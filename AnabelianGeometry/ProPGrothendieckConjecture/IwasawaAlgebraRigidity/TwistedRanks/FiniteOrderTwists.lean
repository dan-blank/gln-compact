import AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.TwistedRanks.RankFromCount
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.RootsOfUnity

noncomputable section
namespace ProPGrothendieck.FreeQuotientUniqueCurveFinGen
open ProPGrothendieck.RestrictedRamification ProPGrothendieck.RestrictedRamification.B Module Matrix AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
theorem a1_gal (k : ℕ) {j : ℕ} (h : ¬ p ∣ j) : ∃ σ : ℂ_[p] ≃+* ℂ_[p], Continuous σ ∧ Continuous σ.symm ∧ (∀ a, σ (NumberFieldCase₂.padicIntToPadicComplex₆ p a) = NumberFieldCase₂.padicIntToPadicComplex₆ p a) ∧ ∀ z : ℂ_[p], z ^ p ^ (k + 1) = 1 → σ z = z ^ j := by
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ (k + 1))
  obtain ⟨s, hs⟩ := IsConjRoot.exists_algEquiv (K := ℚ_[p]) ((SenTheoryCharts.minpoly_padic_primitiveRoot_eq_cyclotomic k.succ_pos (z.pow_of_coprime j ((hp.out.coprime_iff_not_dvd.2 h).symm.pow_right _))).trans (SenTheoryCharts.minpoly_padic_primitiveRoot_eq_cyclotomic k.succ_pos z).symm)
  refine ⟨MulSemiringAction.toRingEquiv (padicAbsGaloisGroup p) ℂ_[p] s, galoisExtendCompletion_continuous s, galoisExtendCompletion_continuous s⁻¹, fun a => (padicAbsGalois_smul_coe s (algebraMap ℚ_[p] _ a)).trans (congrArg _ (s.commutes _)), fun y e => ?_⟩
  obtain ⟨i, -, rfl⟩ := (z.map_of_injective (algebraMap (PadicAlgCl p) ℂ_[p]).injective).eq_pow_of_pow_eq_one e
  rw [pow_right_comm, ← map_pow _ ζ j, ← hs]
  exact (map_pow _ _ i).trans (congrArg (· ^ i) (padicAbsGalois_smul_coe s ζ))
end ProPGrothendieck.FreeQuotientUniqueCurveFinGen
