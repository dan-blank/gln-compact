import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Statement
import Functoriality.SmallRank.Statements.GaloisRepresentations.ConjugateSelfDual
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.Statements.AutomorphyLifting.Polarised
import Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Functoriality.SmallRank.NumberFields.Towers.SplitPrimes
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.KrasnerCrystalline
section

open NumberField IsDedekindDomain Polynomial Filter DworkFamily.St
noncomputable section
namespace AutomorphyLifting.SplitPrimesAndLiftingRestatement
variable {l n : ℕ} [Fact l.Prime] {F : Fld} [NumberField F]

def plP (F : Fld) [NumberField F] (P : Ideal Zb) (hP : P.IsMaximal) : HeightOneSpectrum (𝓞 F) :=
  haveI : (P.under (𝓞 F)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  ⟨P.under (𝓞 F), inferInstance, Ring.ne_bot_of_isMaximal_of_not_isField inferInstance (RingOfIntegers.not_isField F)⟩

theorem ex_over (v : RamanujanSelberg.Pl F) : ∃ P : Ideal Zb, P.IsMaximal ∧ P.under (𝓞 F) = v.asIdeal := by
  have := v.isMaximal
  obtain ⟨P, h1, h2⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) v.asIdeal
    (by
      rw [(RingHom.injective_iff_ker_eq_bot (algebraMap (𝓞 F) Zb)).1
        (FaithfulSMul.algebraMap_injective _ _)]
      exact bot_le)
  exact ⟨P, h1, h2⟩

theorem ev_off (B : Finset ℕ) : ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ P : Ideal Zb, v.asIdeal = P.under (𝓞 F) → Off B P := by
  rw [eventually_cofinite]
  refine (((B.filter Nat.Prime).finite_toSet.biUnion (t := fun p : ℕ =>
      {v : HeightOneSpectrum (𝓞 F) | v.asIdeal ∣ Ideal.span {(p : 𝓞 F)}})
      fun p hp => Ideal.finite_factors (I := Ideal.span {(p : 𝓞 F)}) (by
        rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
        exact (Finset.mem_filter.1 hp).2.ne_zero))).subset fun v hv => ?_
  simp only [Set.mem_setOf_eq, not_forall] at hv
  obtain ⟨P, e, o⟩ := hv
  simp only [Off, not_forall] at o
  obtain ⟨p, a, b, c⟩ := o
  refine Set.mem_biUnion (Finset.mem_filter.2 ⟨a, b⟩) (Ideal.dvd_span_singleton.2 ?_)
  rw [e]
  have : algebraMap (𝓞 F) Zb (p : 𝓞 F) ∈ P := by
    rw [map_natCast]
    exact not_not.1 c
  exact this

theorem unif_ex (v : RamanujanSelberg.Pl F) : ∃ ϖ, RamanujanSelberg.Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have h0 : (π : v.adicCompletion F) ≠ 0 := by
    intro h
    have := v.valuedAdicCompletion_eq_valuation' π
    rw [h, map_zero, hπ] at this
    exact WithZero.exp_ne_zero this.symm
  refine ⟨Units.mk0 _ h0, ?_⟩
  show Valued.v (π : v.adicCompletion F) = _
  rw [v.valuedAdicCompletion_eq_valuation' π, hπ]

theorem sat_unique {φ : RamanujanSelberg.G F n → ℂ} (h : RamanujanSelberg.IsCuspForm φ) {v : RamanujanSelberg.Pl F} {a b : Multiset ℂ}
    (ha : RamanujanSelberg.Sat v φ a) (hb : RamanujanSelberg.Sat v φ b) : a = b := by
  obtain ⟨ϖ, hϖ⟩ := unif_ex v
  obtain ⟨g, hg⟩ : ∃ g, φ g ≠ 0 := by
    by_contra! e
    exact h.ne (funext e)
  have hq : 0 < RamanujanSelberg.q v := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun e => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 e))
  refine RamanujanSelberg.HeckeCosetSatake.vieta (ha.1.trans hb.1.symm) fun i hi => ?_
  have hi' : i ≤ n := ha.1 ▸ hi
  have e := (ha.2.2 ϖ hϖ i hi' g).symm.trans (hb.2.2 ϖ hϖ i hi' g)
  have h2 : (√(RamanujanSelberg.q v) : ℂ) ^ (i * (n - i)) ≠ 0 := by
    refine pow_ne_zero _ ?_
    exact_mod_cast (Real.sqrt_pos.2 hq).ne'
  exact mul_left_cancel₀ h2 (mul_right_cancel₀ hg e)

end AutomorphyLifting.SplitPrimesAndLiftingRestatement
end
end
