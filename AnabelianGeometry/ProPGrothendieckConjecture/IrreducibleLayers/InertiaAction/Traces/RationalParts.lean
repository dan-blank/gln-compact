import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.AdmissibleFunctions
import AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.StatementsCurveGroup
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.SystemsOfRoots

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Matrix Multiplicative Module
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension)
open ProPGrothendieck.CuspidalExtension (KernelConj continuous_kernelConj_apply)
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n} {O : OpenSubgroup X.F} {W W' W'' : Type} [AddCommGroup W] [Module ℂ_[p] W] [AddCommGroup W'] [Module ℂ_[p] W'] [AddCommGroup W''] [Module ℂ_[p] W'']
  {S S' : Submodule ℚ_[p] (X.F → ℚ_[p])} {c c' : X.F → W}
open scoped Classical in
variable (O) in
def cfE : (O.toSubgroup → ℂ_[p]) →ₗ[ℂ_[p]] X.F → ℂ_[p] := .pi fun y => if h : y ∈ O then .proj (⟨y, h⟩ : O.toSubgroup) else 0
attribute [irreducible] cfE
variable (ψ : O.toSubgroup →* ℂ_[p])
def cfL : Submodule ℚ_[p] (X.F → ℚ_[p]) := LinearMap.range (.pi fun y => Dual.eval ℚ_[p] ℂ_[p] (cfE O ψ y))
variable {ψ}
attribute [irreducible] cfL
end ProPGrothendieck.IR.J2
