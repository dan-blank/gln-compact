import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.RadiiAndCharacters
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.ActionOnGroupAlgebra
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.Connection

namespace AbsoluteGrothendieck.MultivariableSenOperator.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries
  Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {S : W4Base p ℂ_[p] (padicInertiaSubgroup p)} {L : LeafData S}
  (Y : leafFunctionData S L)

theorem smul_rootOfUnity_eq_self_of_pow_dvd_chi_sub_one {K : ℕ} (hK : 1 ≤ K) {ζ : ℂ_[p]} (hζ : ζ ^ (p ^ K) = 1) (σ : padicInertiaSubgroup p)
    (hσ : (p : ℤ_[p]) ^ K ∣ (S.chi σ : ℤ_[p]) - 1) : σ • ζ = ζ := by
  refine (S.chi_cyc K ζ hζ σ).trans ?_
  have h1 : PadicInt.toZModPow K ((S.chi σ : ℤ_[p])) = 1 := by
    have h := (PadicInt.ker_toZModPow (p := p) K) ▸ (Ideal.mem_span_singleton.2 hσ)
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at h
    exact h
  rw [h1]
  have : Fact (1 < p ^ K) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
  rw [ZMod.val_one, pow_one]

end

end AbsoluteGrothendieck.MultivariableSenOperator.J
