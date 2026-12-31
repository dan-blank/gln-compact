import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.PrincipalUnitGenerator
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLeafTheorem.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTower.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CyclotomicKernelFixedField.FixedElements

noncomputable section

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

namespace AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem b_gamma : ∃ γ : padicInertiaSubgroup p, (p : ℤ_[p]) ^ 2 ∣ inertiaCyclotomicCharVal p γ - (1 + p) := by
  have hu : IsUnit (1 + (p : ℤ_[p])) := b_isUnit ⟨1, by ring⟩
  obtain ⟨γ, hγ⟩ := AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.onto_all p 2 hu.unit
  refine ⟨γ, ?_⟩
  have h1 : inertiaCyclotomicCharVal p γ - (1 + p) ∈ RingHom.ker (PadicInt.toZModPow (p := p) 2) := by
    rw [RingHom.mem_ker, map_sub, inertiaCyclotomicCharVal, hγ, IsUnit.unit_spec, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h1
  exact h1

theorem b_iota (a : ℤ_[p]) :
    (rankOneBaseCp p).ι a = algebraMap ℚ_[p] ℂ_[p] (a : ℚ_[p]) := rfl

theorem b_iota_norm (a : ℤ_[p]) : ‖(rankOneBaseCp p).ι a‖ = ‖a‖ := by
  rw [b_iota, padicComplex_norm_algebraMap, PadicInt.padic_norm_e_of_padicInt]

theorem b_iota_fix (σ : padicInertiaSubgroup p) (a : ℤ_[p]) : σ • (rankOneBaseCp p).ι a = (rankOneBaseCp p).ι a :=
  completedMaxUnramified_fix σ _ (algebraMap_mem_completedMaxUnramified (a : ℚ_[p]))

theorem b_isom (σ : padicInertiaSubgroup p) (x : ℂ_[p]) : ‖σ • x‖ = ‖x‖ :=
  norm_padicAbsGalois_smul (σ : padicAbsGaloisGroup p) x

theorem b_smul_mul (σ : padicInertiaSubgroup p) (a x : ℂ_[p]) : σ • (a * x) = σ • a * σ • x :=
  map_mul (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) a x

theorem b_smul_sub (σ : padicInertiaSubgroup p) (a x : ℂ_[p]) : σ • (a - x) = σ • a - σ • x :=
  map_sub (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) a x

theorem b_mul_smul (σ τ : padicInertiaSubgroup p) (x : ℂ_[p]) : (σ * τ) • x = σ • (τ • x) :=
  smul_mul_grp σ τ x

end AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData
