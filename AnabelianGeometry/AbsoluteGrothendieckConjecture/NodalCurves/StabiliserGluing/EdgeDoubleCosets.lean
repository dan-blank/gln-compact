import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.StabiliserGluing.Uniqueness
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.NormalisersFlags

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group F'] [TopologicalSpace F']
  [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F'] [TotallyDisconnectedSpace F'] {k k' n g m : ℕ}
  {G : CuspidalGraphOfGroups F k n} {G' : CuspidalGraphOfGroups F' k' n} {α β : Fin g → F'} {x : Fin m → F'}

omit [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F'] [TotallyDisconnectedSpace F'] in
theorem ex_cen {y z t s a b : F'} (h1 : t * y * t⁻¹ * z = 1)
    (h2 : s * (b * y * b⁻¹) * s⁻¹ * (a * z * a⁻¹) = 1) : t⁻¹ * a⁻¹ * s * b * y * (t⁻¹ * a⁻¹ * s * b)⁻¹ = y := by
  have h3 := eq_inv_of_mul_eq_one_left h2
  rw [eq_inv_of_mul_eq_one_right h1] at h3
  calc _ = t⁻¹ * a⁻¹ * (s * (b * y * b⁻¹) * s⁻¹) * a * t := by group
    _ = y := by rw [h3]; group

omit [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F'] [TotallyDisconnectedSpace F'] in
theorem conj_eq_conj_mul_inv_of_conj_eq {y c : F'} (h : c * y * c⁻¹ = y) (a : F') : a * y * a⁻¹ = a * c⁻¹ * y * (a * c⁻¹)⁻¹ :=
  calc _ = a * c⁻¹ * (c * y * c⁻¹) * (a * c⁻¹)⁻¹ := by group
    _ = _ := by rw [h]

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
