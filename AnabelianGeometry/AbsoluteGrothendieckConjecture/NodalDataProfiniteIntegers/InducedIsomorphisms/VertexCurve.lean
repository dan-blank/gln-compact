import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.IntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.CyclotomicCharacter
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.InducedExistenceUniqueness
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.StabiliserGluing.Uniqueness

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll MarkedSurfaceExtensionHypotheses Nod Can)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem apply_mem_procyclic_pi {A ι : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] {y z : ι → A} (h : z ∈ Cyc y)
    (j : ι) : z j ∈ Cyc (y j) := grp_map_mem (Pi.evalMonoidHom (fun _ : ι => A) j) (continuous_apply j) h

theorem conjProcyclic_apply_of_procyclic_eq {A ι : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] {y z : ι → A} (h : Cyc y = Cyc z)
    (j : ι) : ConjCyc (y j) (z j) := by
  refine ⟨1, ?_⟩
  rw [one_mul, inv_one, mul_one]
  exact le_antisymm (grp_le_of_mem (apply_mem_procyclic_pi (h.ge (grp_self z)) j)) (grp_le_of_mem (apply_mem_procyclic_pi (h.le (grp_self y)) j))

variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n}

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
