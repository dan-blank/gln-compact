import AnabelianGeometry.AbsoluteGrothendieckConjecture.CoverHomologyAutomorphisms.FoxCalculus.SemidirectProduct
import AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.PowerAutomorphism.FreeSystemExtension

namespace AbsoluteGrothendieck.CrossedHomProP.FiniteQuotientFoxCalculus
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CrossedHomProP AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_padicInt_of_compatible_toZModPow {X : Type} (c : ∀ k : ℕ, X → ZMod (p ^ k))
    (hc : ∀ k x, ((c (k + 1) x).cast : ZMod (p ^ k)) = c k x) :
    ∃ L : X → ℤ_[p], ∀ k x, PadicInt.toZModPow k (L x) = c k x := by
  have hdvd : ∀ x k, (p : ℤ) ^ k ∣ ((c (k + 1) x).val : ℤ) - ((c k x).val : ℤ) := by
    intro x k
    have h1 := hc k x
    rw [ZMod.cast_eq_val] at h1
    have h2 : (((c k x).val : ℤ) : ZMod (p ^ k)) = (((c (k + 1) x).val : ℤ) : ZMod (p ^ k)) := by
      push_cast; rw [ZMod.natCast_zmod_val, h1]
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h2
    exact_mod_cast this
  refine ⟨fun x => PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub
    (fun k => ((c k x).val : ℤ)) p (hdvd x)), fun k x => ?_⟩
  rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ p (hdvd x)]
  simp

theorem continuous_of_isLocallyConstant_toZModPow {Y : Type} [TopologicalSpace Y] (f : Y → ℤ_[p])
    (hf : ∀ k, IsLocallyConstant fun v => PadicInt.toZModPow k (f v)) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun y => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
  filter_upwards [(hf k).eventually_eq y] with v hv
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ hk
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, hv,
    sub_self]

end
end AbsoluteGrothendieck.CrossedHomProP.FiniteQuotientFoxCalculus
