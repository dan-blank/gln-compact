import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.TorsionPointNormalForm.TaylorCoefficients
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Operators
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.LeafBundle.Main

namespace AbsoluteGrothendieck.SenDataFromTilt.J

open MvPowerSeries Filter Topology AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm AbsoluteGrothendieck.SenOperatorRankOne.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Stmt Finsupp

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section Act

variable {r : ℝ}

theorem smul_eq_of_pow_eq_one_of_isOneModPow {ζ : ℂ_[p]} {n : ℕ} (hζ : ζ ^ (p ^ n) = 1) (σ : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p)
    (hσ : isOneModPow p n (inertiaCyclotomicCharVal p σ)) : σ • ζ = ζ := by
  refine ((rankOneBaseCp p).chi_cyc n ζ hζ σ).trans ?_
  have h1 : PadicInt.toZModPow n ((((rankOneBaseCp p).chi σ : ℤ_[p]ˣ) : ℤ_[p])) = 1 := by
    have hk : (((rankOneBaseCp p).chi σ : ℤ_[p]ˣ) : ℤ_[p]) - 1 ∈ RingHom.ker (PadicInt.toZModPow (p := p) n) := by
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
      exact hσ
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hk
    exact hk
  rw [h1, ZMod.val_one_eq_one_mod]
  have hd := Nat.mod_add_div 1 (p ^ n)
  conv_rhs => rw [← pow_one ζ, ← hd, pow_add, pow_mul, hζ, one_pow, mul_one]

end Act

end

end AbsoluteGrothendieck.SenDataFromTilt.J
