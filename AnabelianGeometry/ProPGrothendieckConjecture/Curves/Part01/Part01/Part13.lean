import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.AffineCurveTowers.PuncturedCurveTower
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.ClosureOfConstants
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MarkedLine.IntegerPoints
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CuspCoordinates.CuspidalDivisorRoots
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.SmallAdditiveMap
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Pairing.SurfaceWithAddedCusp

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open IntermediateField Multiplicative AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.AbsoluteGenusZero
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped commutatorElement
variable {p : ℕ} [Fact p.Prime] {Ω F Q : Type} [Field Ω] [Algebra (Qb p) Ω] [Field F] [Algebra (Qb p) F] [Group Q] [TopologicalSpace Q] {M : IntermediateField (Qb p) Ω} {C : Set (ValuationSubring M)}
  {h : Ge M →* Q} {V : ValuationSubring Ω}
theorem place_of_algebraMap_mem_of_ne_top (a : ∀ c, algebraMap (Qb p) Ω c ∈ V) (b : V ≠ ⊤) : IsPlaceTrivialOnConstants (Qb p) V := ⟨b, fun _ o => let ⟨c, e⟩ := exists_algebraMap_eq_of_algebraic_constant o; e ▸ a c⟩
variable [IsAlgClosed Ω]
theorem forall_top_fixed_iff_mem_range_val [Algebra.IsAlgebraic M Ω] (z : Ω) : (∀ s ∈ (⊤ : Subgroup (Ge M)), s.1 z = z) ↔ ∃ w, M.val w = z :=
  have := isGalois_of_isAlgebraic₂ (M := M)
  ⟨fun o => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M) z).2 fun s => o ⟨s, algEquiv_mem_geometricGroup s⟩ trivial, fun ⟨w, e⟩ s _ => e ▸ s.1.commutes w⟩
variable (h) in
def brM {g n : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p g n Q) (V : Fin n → ValuationSubring Ω) : Prop := (∀ i, IsPlaceTrivialOnConstants (Qb p) (V i) ∧ AbsoluteGenusZero.InertiaImage h (V i) = Set.range (S.c i) ∧ ∀ j, (∀ z ∈ M, z ∈ V i ↔ z ∈ V j) → j = i) ∧
  ∀ U, IsPlaceTrivialOnConstants (Qb p) U → AbsoluteGenusZero.InertiaImage h U = {1} ∨ ∃ (i : _) (s : Ge M), ∀ z, s.1 z ∈ U ↔ z ∈ V i
variable (h) in
def brT (T : BranchedGaloisCover (Qb p) Q) (ε : T.KK →ₐ[Qb p] Ω) : Prop := (∀ s z, ε (T.af (h s) z) = s.1 (ε z)) ∧ ∀ z, (∀ s ∈ h.ker, s.1 z = z) ↔ ∃ w, ε w = z
variable [Pf Q]
end ProPGrothendieck.CurveTowers.A.P
