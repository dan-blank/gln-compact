import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.SubPadicGalois
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.NonconstantUnit

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
def InnerActingElements (p : ℕ) {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) (C : Set (ValuationSubring L)) : Subgroup (Ω ≃ₐ[L] Ω) :=
  Ge L ⊔ Subgroup.closure {s | ∀ u ∈ Ge L, s * u * s⁻¹ * u⁻¹ ∈ (MaxProPUnramifiedKernel L C p).map (Ge L).subtype}
def ForAllOuterActionKernels (T : ∀ (G : Type) [Group G], Subgroup G → Prop → Prop → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) C,
  p ≠ 2 → IsSubPadic p K → Cv L C → (∃ x y : Ge L, x * y * x⁻¹ * y⁻¹ ∉ MaxProPUnramifiedKernel L C p) → T (Ω ≃ₐ[L] Ω) (InnerActingElements p L C) (HasNonconstantProPUnit p L C) (MaxProPUnramifiedKernel L C p ≠ MaxProPUnramifiedKernel L ∅ p)
def AX' (T : (_ _ _ : Prop) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (k K Ω : Type) [Field k] [Field K] [CharZero K] [Algebra k K] [IsGalois k K] [Group.IsSolvable (K ≃ₐ[k] K)] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
  (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω] C, p ≠ 2 → p ∈ P → IsSubPadic p k → L.FG → Algebra.trdeg K L = 1 → C.Finite → (∃ x y : Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p}) →
    T (∃ u, IsNonconstantCoveringUnit {p} L C u) (NuS L C {p} ≠ NuS L ∅ {p}) (HasInfiniteOuterImage₂ P L C)
end ProPGrothendieck.HyperbolicCurves
