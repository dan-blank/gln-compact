import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.TateBound

noncomputable section

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

namespace AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem b_HH0_chi {h : padicInertiaSubgroup p} (hh : h ∈ cyclotomicCharKer p) : inertiaCyclotomicCharVal p h = 1 := by
  have h1 : inertiaCyclotomicChar p h = 1 := MonoidHom.mem_ker.1 hh
  rw [inertiaCyclotomicCharVal, h1, Units.val_one]

theorem b_HH0_conj (σ h : padicInertiaSubgroup p) (hh : h ∈ cyclotomicCharKer p) :
    σ⁻¹ * h * σ ∈ cyclotomicCharKer p := by
  have h1 : inertiaCyclotomicChar p h = 1 := MonoidHom.mem_ker.1 hh
  show σ⁻¹ * h * σ ∈ (inertiaCyclotomicChar p).ker
  rw [MonoidHom.mem_ker, map_mul, map_mul, h1, mul_one, map_inv, inv_mul_cancel]

theorem b_HH0_comm (σ γ : padicInertiaSubgroup p) : (σ * γ)⁻¹ * (γ * σ) ∈ cyclotomicCharKer p := by
  show (σ * γ)⁻¹ * (γ * σ) ∈ (inertiaCyclotomicChar p).ker
  rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, mul_comm (inertiaCyclotomicChar p γ),
    inv_mul_cancel]

theorem b_smul_neg (σ : padicInertiaSubgroup p) (x : ℂ_[p]) : σ • (-x) = -(σ • x) :=
  map_neg (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) x

variable {E : padicInertiaSubgroup p → ℂ_[p]}

end AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData
