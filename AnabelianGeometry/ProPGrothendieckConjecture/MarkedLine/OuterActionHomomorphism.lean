import AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Statements
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.CrossRatios
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Lifting
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.KernelAndConstants
import AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.ModelsAndCentres
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.Statements
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part18

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField
section
variable {k κ Ω Q : Type} [Field k] [Field κ] [Algebra k κ] [IsAlgClosure k κ] [Field Ω] [Algebra k Ω] (θ : κ →ₐ[k] Ω) (M : IntermediateField k Ω)
theorem exists_algEquiv_algebraicClosure_coe_eq : ∃ ε : κ ≃ₐ[k] algebraicClosure k Ω, ∀ y, (ε y : Ω) = θ y := by
  have := IsAlgClosure.isAlgClosed k (K := κ)
  let f : κ →ₐ[k] algebraicClosure k Ω := θ.codRestrict (algebraicClosure k Ω).toSubalgebra fun y =>
    mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic y).algHom θ)
  exact ⟨.ofBijective f (IsAlgClosed.ringHom_bijective_of_isIntegral f.toRingHom (RingHom.IsIntegral.tower_top (algebraMap k κ) _ (by
    rw [show f.toRingHom.comp _ = _ from f.comp_algebraMap]; exact fun y => Algebra.IsIntegral.isIntegral y))), fun _ => rfl⟩
end
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {n : ℕ} {x : Fin n → Q} {k κ : Type} [Field k] [Field κ] [Algebra k κ]
  {ζ : ℕ → κ} {a : Fin n → k} (T : MarkedPuncturedLine p x ζ a)
end ProPGrothendieck.MarkedLine
