import Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.SL2Embedding
import Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.TateIntegral
import Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.CasselmanCriterion
import Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.WhittakerFunctional
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients
attribute [-simp] Sum.forall
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.CasselmanShalikaSymplectic AutomorphicRepresentationsGL.Sp
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} [NeZero n]
open MeasureTheory LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicComparison (GLv)
variable {ψ : AddChar (Fv F v) Circle} {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)} {W : Sp n (Fv F v) → ℂ}
  {κ : (Fv F v)ˣ →* ℂˣ} {χ : Fv F v → ℂ} {ρ : AutomorphicComparison.Rp (GLv (Fin 1) v)}
theorem Dat.ne (D : Dat ψ 𝒲 W) {h u} (hu : u ∈ BorelUnipotentRadicalSp v n) (hc : ∀ x, h * x = x * h) : W (u * h) ≠ 0 := by
  rw [D.wm.2 W D.mem u hu]
  refine mul_ne_zero (inv_ne_zero (Circle.coe_ne_zero _)) ?_
  simpa [rt] using sphOneSp v n ψ D.odd 𝒲 D.wm _ (D.wm.1.1 h W D.mem) (fun e => by
    simpa [rt, D.sph.1] using congrFun e h⁻¹) fun k hk => by rw [← rightTranslate_mul₂, ← hc, rightTranslate_mul₂, D.sph.2 k hk]
variable {f : SU κ 𝒲} {hf : f ∈ fx (πS κ 𝒲) (Kv _ v)} {α : (Fv F v)ˣ} {y : Sp n (Fv F v)}
end LocalCoefficients.SymplecticLocalCoefficients
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients
attribute [-simp] Sum.forall
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.CasselmanShalikaSymplectic AutomorphicRepresentationsGL.Sp
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
open MeasureTheory LocalCoefficients.SymplecticLocalCoefficients₂ LocalHarmonicAnalysis.MirabolicRankinSelberg
open AutomorphicComparison (GLv)
theorem IsUnramifiedLocalCharacter₂.pow {κ : (Fv F v)ˣ →* ℂˣ} (U : IsUnramifiedLocalCharacter₂ κ) {a : (Fv F v)ˣ} {m : ℤ} (h : ‖a.val‖ = qv v ^ (-m)) : κ a = κ (unif v) ^ m := by
  rw [← map_zpow, eq_comm, ← inv_mul_eq_one, ← map_inv, ← map_mul]
  refine U _ ?_
  rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, h, norm_unif_zpow]
  exact inv_mul_cancel₀ (zpow_pos (residueCard_pos₃ v) _).ne'
end LocalCoefficients.SymplecticLocalCoefficients
end
end
