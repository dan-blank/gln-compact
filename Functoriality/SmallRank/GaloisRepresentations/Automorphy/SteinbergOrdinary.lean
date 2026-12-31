import Functoriality.SmallRank.GaloisRepresentations.Automorphy.SteinbergIwahoriVector
import Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL
namespace SteinbergAndConvergenceLemmas
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open AdelicSymplecticBasics (Fv)
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ}
theorem memSubgroupProduct_mul_iwahori_iff {a} (h : a ∈ Iwb v n 1) {g} : Om (LowerTriangularBorel v n) (N0 v n) (g * a) ↔ Om (LowerTriangularBorel v n) (N0 v n) g :=
  memSubgroupProduct_mul_right N_J (fun _ h => (J_fac h).imp fun _ h => ⟨h.1, h.2.1⟩) h
theorem fn_J {Y : Type} [AddCommGroup Y] [Module ℂ Y] (z : ℂ) (y : Y) {a} (h : a ∈ Iwb v n 1) :
    rt a (fn (LowerTriangularBorel v n) (N0 v n) (dz z) y) = fn (LowerTriangularBorel v n) (N0 v n) (dz z) y := funext fun g => by
  simp only [rt, fn, memSubgroupProduct_mul_iwahori_iff h, map_mul, dz_eq_one_of_mem_integralGL z (J_K h), mul_one]
theorem dz_tG_eq_prod_norm_cpow (z : ℂ) (ν : Fin n → ℤ) : (dz z (LocalHarmonicAnalysis.Jac.tG v ν) : ℂ) = ∏ i, (‖(unif v ^ ν i).val‖ : ℂ) ^ z := by
  show (‖(diagonal _).det‖ : ℂ) ^ z = _
  rw [det_diagonal, norm_prod, Lc.cpow_prod _ _ fun _ => norm_nonneg _]
end SteinbergAndConvergenceLemmas
open CharactersWithLocalConditions AutomorphyLiftingStatement SteinbergAndConvergenceLemmas
end AutomorphicRepresentationsGL
