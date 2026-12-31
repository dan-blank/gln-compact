import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Defs
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.Steps.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Vertices.NonvanishingPairing
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.ClassStabilizer
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.InnerMapStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.InnerModuloSubgroup
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.SaturatedLogarithmStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Frame.Matrix
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.CentralCocycleGluing
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleEquations.Main

noncomputable section
namespace ProPGrothendieck.SO.SurfaceGraphMultiplier
open ProPGrothendieck.SO.M AbsoluteGrothendieck AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups MulAut Multiplicative
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup MarkedGroupWithDouble)
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] {τ : Multiplicative ℤ_[p] →* MulAut F} {s : MulAut F} {q u : ℤ_[p]ˣ}
omit [TopologicalSpace F] in
theorem exists_conj_compatible_pow {D : Type} [Group D] {ι : D →* F} {s' : MulAut D} (h : ∃ f, ∀ y, s (ι y) = f * ι (s' y) * f⁻¹) (n : ℕ) : ∃ f, ∀ y, (s ^ n) (ι y) = f * ι ((s' ^ n) y) * f⁻¹ := by
  obtain ⟨f, h⟩ := h
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n i => exact i.elim fun g o => ⟨s g * f, fun y => by simp [pow_succ', o, h, mul_assoc]⟩
variable [IsTopologicalGroup F]
omit [IsTopologicalGroup F] in
theorem exists_Pw_conj_of_Kp {k n} {G : CuspidalGraphOfGroups F k n} (h : KeepsFlagsWithExponent s u G) (e) : ∃ f, MarkedGraphOfGroups.IsPadicPower₄ p (G.c e) u (f⁻¹ * s (G.c e) * f) := by
  obtain ⟨I, a, f, -, b⟩ := h
  obtain ⟨d, -, o⟩ := b (.inl (e, true))
  exact ⟨_, by rwa [a] at o⟩
end
theorem isOfFinOrder_div_of_pow_div_pow {A : Type} [CommGroup A] {a b : A} {N : ℕ} (n : N ≠ 0) (h : IsOfFinOrder (a ^ N / b ^ N)) : IsOfFinOrder (a / b) := (div_pow a b N ▸ h).of_pow n
end ProPGrothendieck.SO.SurfaceGraphMultiplier
