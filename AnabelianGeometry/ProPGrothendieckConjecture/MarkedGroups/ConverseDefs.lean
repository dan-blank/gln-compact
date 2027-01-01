import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OuterActionOfCurve
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HyperbolicCurveGroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Defs

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open Filter Topology
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (Cusp)
section
variable (p : ℕ) [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] {n : ℕ} (x : Fin n → Q) (j : Q →* E)
def MarkInertiaGroups : Set (Set Q) := insert {1} {S | ∃ c q, S = Cyc (q * x c * q⁻¹)}
def NoFiniteProPOrbitOffMarks : Prop := ∀ y ≠ 1, y ∉ Cusp x → Tendsto (fun k : ℕ => y ^ p ^ k) atTop (𝓝 1) → ∀ U : OpenSubgroup E, ∃ e ∈ U, ∀ q, e * j y * e⁻¹ ∉ (Cyc (q * y * q⁻¹)).map j
def ActsOnMarksAsRootsOfUnity {Ω : Type} [Monoid Ω] (π : E → Ω → Ω) : Prop := ∀ e c, ∃ f y, j y = e * j (x c) * e⁻¹ ∧ ∀ (N : OpenNormalSubgroup Q) (a : ℕ), (∀ ζ, ζ ^ N.toSubgroup.index = 1 → π e ζ = ζ ^ a) → f * y * f⁻¹ * (x c ^ a)⁻¹ ∈ N
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {F : IntermediateField K Ω} (π : E →* (Ω ≃ₐ[F] Ω)) {R : Subalgebra K Ω} (m : Ideal (integralClosure R Ω))
end
def ForallProfiniteExtension (K : Type) [Field K] (T : ∀ (Ω Q E : Type) [Field Ω] [Algebra K Ω] (F : IntermediateField K Ω) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E],
    Subalgebra K Ω → (Q →* E) → (E →* (Ω ≃ₐ[F] Ω)) → Prop) : Prop :=
  ∀ (Ω Q E : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω) [Algebra.IsAlgebraic F Ω] (A : Finset Ω) (R : Subalgebra K Ω)
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)),
    F = IntermediateField.adjoin K A → R = Algebra.adjoin K A → Continuous j → Function.Injective j → Continuous π → Function.Surjective π → π.ker = j.range →
    (∀ m : Ideal (integralClosure R Ω), m.IsMaximal → ∀ s : Ω ≃ₐ[F] Ω, (∀ y z : integralClosure R Ω, z.1 = s y → z - y ∈ m) → ∃ e, π e = s ∧ ∀ q, e * j q = j q * e) → T Ω Q E F R j π
end ProPGrothendieck.MarkedSurfaceGroups
