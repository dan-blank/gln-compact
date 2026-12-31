import Functoriality.SmallRank.LFunctions.Unfolding.FourierExpansion
import Functoriality.SmallRank.LFunctions.LocalSections.SphericalLine
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E6
open AdelicSymplecticBasics AbstractUnfolding AdelicThetaCover E4
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable {κ : ℝ} {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n}
  {C : SemilocalMetaplecticCovers ψ n} {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)}
  {f : AdelicMetaplecticGroup C M → ℂ} {ΦR : C.S} {Φ : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1}
theorem adelicHeight_siegelRadical_mul {u : GA F S0 n} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) (g) : AdelicIwasawaHeight (u * g) = AdelicIwasawaHeight g := by
  simpa [adelicSiegelLevi_one, abDet_one] using adelicHeight_siegelParabolic_mul 1 hu g
theorem adelicHeight_mA_mul_of_abDet_eq_one {a : AdelicGL F S0 (Fin n)} (ha : abDet a = 1) (g) : AdelicIwasawaHeight (mA a * g) = AdelicIwasawaHeight g := by
  simpa [ha] using adelicHeight_siegelParabolic_mul a (one_mem _) g
theorem adelicHeight_rational_levi_mul (a : GL (Fin n) F) (g : GA F S0 n) : AdelicIwasawaHeight (ιG S0 (mS a) * g) = AdelicIwasawaHeight g := by
  rw [← mA_ratGL_eq_siegelLevi, adelicHeight_mA_mul_of_abDet_eq_one (adelicAbsDet_rationalGL a)]
theorem adelicIwasawaHeight_borelRadical_mul {x : GA F S0 n} (hx : x ∈ adelicUnipotentRadicalSp S0 (wtB n)) (g) : AdelicIwasawaHeight (x * g) = AdelicIwasawaHeight g := by
  obtain ⟨a, ha, u, hu, rfl⟩ := exists_borelRadical_decomposition hx
  rw [mul_assoc, adelicHeight_mA_mul_of_abDet_eq_one (mem_normOneAdelicGL_iff.1 (adelicRadicalGL_le_normOne _ ha)), adelicHeight_siegelRadical_mul hu]
end SymplecticTransfer.E6
