import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Traces.RationalParts

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Matrix Multiplicative Module Polynomial
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension)
open ProPGrothendieck.CuspidalExtension (KernelConj continuous_kernelConj_apply)
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n} (ζ : (X.E → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) {O : OpenSubgroup X.F} {W W' W'' : Type} [AddCommGroup W] [Module ℂ_[p] W] [AddCommGroup W'] [Module ℂ_[p] W']
  [AddCommGroup W''] [Module ℂ_[p] W''] {S : Submodule ℚ_[p] (X.F → ℚ_[p])} {c : X.F → W}
variable [Module.Finite ℂ_[p] W] [Module.Finite ℂ_[p] W'] [Module.Finite ℂ_[p] W'']
variable (W) in
def cfZ : (X.E → W) →ₗ[ℂ_[p]] W := (evalEquiv ℂ_[p] W).symm.toLinearMap ∘ₗ LinearMap.mk₂ ℂ_[p] (fun h (l : Dual ℂ_[p] W) => ζ (l.compLeft _ h)) (fun _ _ _ => by simp only [map_add]) (fun _ _ _ => by simp only [map_smul])
  (fun _ _ _ => map_add ζ ..) fun _ _ _ => map_smul ζ ..
attribute [irreducible] cfZ
variable {ζ}
variable (k3 : K3) (k4 : K4) (o : p ≠ 2) (z : IsSemisimplePoint ζ)
include k4 o z
variable {ρ : X.F → End ℂ_[p] W} (r : IsAdmissibleFunction O ρ)
include r
include k3
omit r
variable {B : Type} [CommRing B] [Algebra ℂ_[p] B] {m : ℕ}
end ProPGrothendieck.IR.J2
