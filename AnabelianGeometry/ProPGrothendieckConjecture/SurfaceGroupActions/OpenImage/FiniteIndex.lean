import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoveringInertiaStatements
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.TowerAssembly

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionFirstCase
open Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.OpenSubgroupCriterionThirdCase AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
theorem index_ne_zero_of_map_to_finite {G T : Type} [Group G] [Finite T] (H : Subgroup G) (f : G → T) (h : ∀ a b, f a = f b → a⁻¹ * b ∈ H) : H.index ≠ 0 := by
  have : Finite (G ⧸ H) := Finite.of_injective (fun q : G ⧸ H => f q.out) fun x y e => by
    rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y]; exact QuotientGroup.eq.2 (h _ _ e)
  exact Subgroup.index_ne_zero_of_finite
theorem finite_orbit_of_fixing_transcendenceBasis {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] {t : ι → Ω} (tb : IsTranscendenceBasis k t) (z : Ω) :
    {w | ∃ s : Ω ≃ₐ[k] Ω, (∀ l, s (t l) = t l) ∧ w = s z}.Finite := by
  obtain ⟨P, h0, hP⟩ := tb.isAlgebraic.isAlgebraic z
  refine (P.rootSet_finite Ω).subset ?_
  rintro _ ⟨s, hs, rfl⟩
  have k1 : Algebra.adjoin k (Set.range t) ≤ AlgHom.equalizer (s : Ω →ₐ[k] Ω) (AlgHom.id k Ω) := Algebra.adjoin_le (by rintro _ ⟨l, rfl⟩; exact hs l)
  let u : Ω →ₐ[Algebra.adjoin k (Set.range t)] Ω := { (s : Ω →+* Ω) with commutes' := fun a => k1 a.2 }
  exact Polynomial.mem_rootSet.2 ⟨h0, (Polynomial.aeval_algHom_apply u z P).trans (by rw [hP, map_zero])⟩
theorem continuous_action_of_conj_embedding {Q E : Type} [Group Q] [TopologicalSpace Q] [CompactSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] {j : Q →* E} {κ : E →* MulAut Q}
    (cj : Continuous j) (ij : Function.Injective j) (h : ∀ e q, j (κ e q) = e * j q * e⁻¹) : Continuous fun x : E × Q => κ x.1 x.2 :=
  (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (by simp only [Function.comp_def, h]; fun_prop)
end ProPGrothendieck.OpenSubgroupCriterionFirstCase
