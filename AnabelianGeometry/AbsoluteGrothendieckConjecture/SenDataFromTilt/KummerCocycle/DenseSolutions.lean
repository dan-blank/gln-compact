import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.GaloisData
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CyclotomicKernelFixedField.FixedElements

noncomputable section

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt

namespace AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem bd_smul_add (σ : padicInertiaSubgroup p) (x y : ℂ_[p]) : σ • (x + y) = σ • x + σ • y :=
  map_add (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) x y

theorem bd_smul_inv (σ : padicInertiaSubgroup p) (x : ℂ_[p]) : σ • x⁻¹ = (σ • x)⁻¹ :=
  map_inv₀ (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) x

theorem bd_ι_mem (a : ℤ_[p]) : (rankOneBaseCp p).ι a ∈ completedMaxUnramified p :=
  algebraMap_mem_completedMaxUnramified (a : ℚ_[p])

end AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData
