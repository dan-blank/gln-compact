import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part15

noncomputable section
namespace ProPGrothendieck.CurveTowers.S
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK}
  {X : CharPTower p} {A : Subring T.KK} {r : A →+* X.E} {ρ : Y.Q →* X.F} (h : p0B T v D x X A r ρ)
theorem p0_int {k E : Type} [Field k] [IsAlgClosed k] [Field E] [Algebra k E] (y b : E) : IsIntegral (Algebra.adjoin k {y}) b ↔ ∀ W : ValuationSubring E, IsPlaceTrivialOnConstants k W → y ∈ W → b ∈ W := by
  refine ⟨fun i W w m => mem_valuationSubring_of_isIntegral₆ i W fun c => ?_, fun i => isIntegral_of_forall_valuationSubring_mem fun W w => ?_⟩
  · exact (Algebra.adjoin_le (S := ⟨W.toSubring.toSubsemiring, fun c => w.2 _ (isAlgebraic_algebraMap c)⟩) (Set.singleton_subset_iff.2 m)) c.2
  · by_cases t : W = ⊤
    · exact t ▸ trivial
    refine i W ⟨t, fun z a => ?_⟩ (w ⟨y, Algebra.self_mem_adjoin_singleton k y⟩)
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one k z (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible a.isIntegral))
    exact w (algebraMap k _ c)
include h
variable {W : ValuationSubring X.E} {W' : ValuationSubring T.KK} (P : IsSpecialFibrePoint₂ p v W') (e : ∀ a : A, a.1 ∈ W' ↔ r a ∈ W)
include P e
end ProPGrothendieck.CurveTowers.S
