import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart01
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.CocycleTraces.GermFilter
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.BoundedUnramified
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Inertia
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.Main

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles Polynomial AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal NormedSpace
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
theorem eq_zero_of_smul_eq_cyclotomicChar_mul_via_tate (hp : p ≠ 2) (U : OpenSubgroup (padicAbsGaloisGroup p)) (c : ℂ_[p]) (h : ∀ σ ∈ U, σ • c = zC p (padicCyclotomicChar σ : ℤ_[p]ˣ) * c) : c = 0 := by
  by_contra n
  obtain ⟨G, o, -, k⟩ := CharacterOnH2FromWeights.inertiaStableLineFixed_holds p hp (U.toSubgroup.comap (padicInertiaSubgroup p).subtype) (fun σ => (padicCyclotomicChar σ.1 : ℤ_[p]ˣ)) c (U.isOpen.preimage continuous_subtype_val) n fun σ m => h σ m
  obtain ⟨t, ot, e⟩ := isOpen_induced_iff.1 o
  have h1 : t ∈ nhds (1 : padicAbsGaloisGroup p) := ot.mem_nhds (show (1 : padicInertiaSubgroup p) ∈ Subtype.val ⁻¹' t from e ▸ G.one_mem)
  obtain ⟨E, fE, hE⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 h1
  obtain ⟨c, hc⟩ := (openSubgroupsFiniteConstants_holds p).2 E.fixingSubgroup E.fixingSubgroup_isOpen
  obtain ⟨σ, m, f, ne⟩ := (ine_holds_inertia (p := p)).2 c
  have h2 : (⟨σ, m⟩ : padicInertiaSubgroup p) ∈ (G : Set (padicInertiaSubgroup p)) := e ▸ hE (hc σ f)
  exact ne (Units.ext (k _ h2))
end ProPGrothendieck.SurfaceActionWeightCriterion
