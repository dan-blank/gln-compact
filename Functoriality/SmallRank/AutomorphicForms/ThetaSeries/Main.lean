import Functoriality.SmallRank.AutomorphicForms.ThetaSeries.LocalBounds
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
noncomputable section
namespace SymplecticTransfer.AdelicThetaCover
open AdelicSymplecticBasics GlobalWeilRepresentation
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
variable (ΦR : C.S) {Φ : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1}
theorem continuous_metaplecticProjection_mul_real (x : AdelicMetaplecticGroup C M) : Continuous fun y => prH C M (x * ((y, 1), 1)) := by
  simp only [prH, SemilocalMetaplecticCovers.pr, Prod.fst_mul, Prod.snd_mul, mul_one]
  exact ((continuous_pi fun w => (C.re w).cov.continuous.comp
    (continuous_const.mul (continuous_apply w))).prodMk continuous_const).prodMk continuous_const
end SymplecticTransfer.AdelicThetaCover
