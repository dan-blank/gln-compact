import AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.PowerAutomorphism.FreeSystemExtension

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem mulAut_pow_apply_eq_iterate₂ (φ : MulAut F) (n : ℕ) (g : F) : (φ ^ n) g = (⇑φ)^[n] g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih => rw [pow_succ, MulAut.mul_apply, ih, Function.iterate_succ_apply]

end
end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism
