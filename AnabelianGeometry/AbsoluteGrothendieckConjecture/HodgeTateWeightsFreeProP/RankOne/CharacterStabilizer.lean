import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.Statement

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt Topology Filter

noncomputable section

variable {p : ℕ} [Fact p.Prime]

example (σ : padicInertiaSubgroup p) (a b : ℂ_[p]) : σ • (a * b) = σ • a * σ • b := smul_mul' σ a b

def cyclotomicKerModPow (p : ℕ) [Fact p.Prime] (n : ℕ) : Subgroup (padicInertiaSubgroup p) :=
  ((PadicInt.toZModPow (p := p) n).toMonoidHom.comp
    ((Units.coeHom ℤ_[p]).comp (inertiaCyclotomicChar p))).ker

theorem cyclotomicKerModPow_iff (n : ℕ) (σ : padicInertiaSubgroup p) :
    σ ∈ cyclotomicKerModPow p n ↔ ‖((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  rw [show σ ∈ cyclotomicKerModPow p n ↔
      PadicInt.toZModPow n ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) = 1 from Iff.rfl,
    PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
    map_one, sub_eq_zero]

theorem cyclotomicKerModPow_open (n : ℕ) : IsOpen (cyclotomicKerModPow p n : Set (padicInertiaSubgroup p)) := by
  have : (cyclotomicKerModPow p n : Set (padicInertiaSubgroup p)) =
      (fun σ : padicInertiaSubgroup p => ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) - 1) ⁻¹'
        {u | ‖u‖ < (p : ℝ) ^ (-(n : ℤ) + 1)} := by
    ext σ
    simp only [SetLike.mem_coe, cyclotomicKerModPow_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    exact PadicInt.norm_le_pow_iff_norm_lt_pow_add_one _ _
  rw [this]
  exact (isOpen_lt continuous_norm continuous_const).preimage
    ((inertiaCyclotomicChar_cont (p := p)).sub continuous_const)

theorem padicAbsGalois_smul_mul (τ : padicAbsGaloisGroup p) (a b : ℂ_[p]) : τ • (a * b) = τ • a * τ • b := by
  rw [padicAbsGalois_smul_def, padicAbsGalois_smul_def, padicAbsGalois_smul_def, map_mul]

theorem padicAbsGalois_smul_sub (τ : padicAbsGaloisGroup p) (a b : ℂ_[p]) : τ • (a - b) = τ • a - τ • b := by
  rw [padicAbsGalois_smul_def, padicAbsGalois_smul_def, padicAbsGalois_smul_def, map_sub]

theorem galois_smul_one_padicComplex (τ : padicAbsGaloisGroup p) : τ • (1 : ℂ_[p]) = 1 := by
  rw [padicAbsGalois_smul_def, map_one]

theorem padicInertia_smul_eq_coe_smul (σ : padicInertiaSubgroup p) (a : ℂ_[p]) : σ • a = (σ : padicAbsGaloisGroup p) • a := rfl

variable {F : Type} [Group F] [TopologicalSpace F]

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
