import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.KummerCocycles
import Functoriality.SmallRank.ClassFieldTheory.LocallyAlgebraic.CharacterPeriods
import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.EndomorphismDegree.JacobianEulerCharacteristicLeadingCoefficient
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TorsionSubschemes.JacobianKernelRank
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalPoints.LiftAlongSurjective
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalPoints.FinitePointsOfFinite
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Homomorphisms.JacobianExtensionFromGenericFibre
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannRoch.JacobianEulerCharacteristicOfTensorPower
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.IsoInvariance
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.SectionsRankOfVanishing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.FiniteOfFiniteBySections
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.TensorPowerVanishing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.OverField
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.Pullback
import Functoriality.SmallRank.Statements.SolubleTransfers.Statement
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RelativeGroupLaw.JacobianImageOfHomomorphism
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianSmoothOfCharZero
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianQuasiRetractionOntoProperSubgroup
import Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.CyclicDescent
import Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.Main
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.OrdinaryRepresentations
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField PadicInt Filter
open EllipticTateModule (IsOpenKernelHom IsValuationRingOf ez zO)
open TotallyRealModularity.P.H
open TotallyRealModularity.FontaineLaffaille.h (Tm)
noncomputable section
namespace TotallyRealModularity.H.r
variable {l : ℕ} [hl : Fact l.Prime] {ζ : ℕ → Qb}
instance chr : CharP (kl l) l := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
  rw [← map_natCast (residue (Ol l))]; exact LocalLiftingRing.res_eq_zero.2 (by simpa using LocalLiftingRing.norm_natCast_lt_one_and_ne_zero.1))
def zk (l : ℕ) [Fact l.Prime] : ZMod l →+* kl l := ZMod.castHom dvd_rfl _
lemma natCast_val_eq_zmodEmbedding (a : ZMod l) : (a.val : kl l) = zk l a := by rw [zk, ZMod.castHom_apply, ZMod.cast_eq_val]
lemma residue_cyclotomic_eq_zmodEmbedding (g : G) : residue _ (eo l g) = zk l (eb l g) := (residue_padicInt _).trans (natCast_val_eq_zmodEmbedding _)
variable {D : Subgroup G}
variable {F : Fld} {P : Ideal Zb} {ψ : G → (Ol l)ˣ} {f : G → kl l}
end TotallyRealModularity.H.r
end
end
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField PadicInt Filter
open EllipticTateModule (IsOpenKernelHom IsValuationRingOf ez zO)
open TotallyRealModularity.FontaineLaffaille.h (Tm)
noncomputable section
namespace TotallyRealModularity.H.r
variable {l : ℕ} [hl : Fact l.Prime] {ζ : ℕ → Qb}
section tri
variable {k : Type} [Field k] {D : Subgroup G}
lemma eig {ρ : Rep 2 k} (h : ¬ Irr D ρ) : ∃ v : Fin 2 → k, v ≠ 0 ∧
    ∀ g ∈ D, v 0 * ((ρ g).val *ᵥ v) 1 = v 1 * ((ρ g).val *ᵥ v) 0 := by
  simp only [Irr, not_forall, not_or] at h
  obtain ⟨V, st, n0, n1⟩ := h
  obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n0
  refine ⟨v, v0, fun g hg => by_contra fun n => n1 (eq_top_iff.2 fun u _ => ?_)⟩
  have hw := st g hg v hv
  generalize (ρ g).val *ᵥ v = w at *
  have d := mul_inv_cancel₀ (sub_ne_zero.2 n)
  generalize (v 0 * w 1 - v 1 * w 0)⁻¹ = x at d
  convert V.add_mem (V.smul_mem ((u 0 * w 1 - u 1 * w 0) * x) hv) (V.smul_mem ((v 0 * u 1 - v 1 * u 0) * x) hw) using 1
  ext i; fin_cases i <;> simp
  · linear_combination -u 0 * d
  · linear_combination -u 1 * d
def Tri (S : Subfield k) (D : Subgroup G) (ρ : Rep 2 k) : Prop := ∃ (Z : GL (Fin 2) k) (a b d : G → k), ∀ g ∈ D,
  (ρ g).val * Z.val = Z.val * !![a g, b g; 0, d g] ∧ b g / d g ∈ S
end tri
end TotallyRealModularity.H.r
end
end
