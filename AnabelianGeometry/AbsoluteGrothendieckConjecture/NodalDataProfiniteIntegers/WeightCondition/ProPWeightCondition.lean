import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.WeightCondition.VertexGroupWeights
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.WeightCondition.SmallInertiaSubgroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.InertiaExtension.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.WeightCondition.SubgroupLevel
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.ExtensionFunctoriality
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.NormalisersFlags

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj HasFiniteConjClassOrbit)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll MkAll cu IsOpenNormalInExtension Quo QuotientIsMarkedExtension IsQuotE ListsCuspDoubleCosets Img Up)
open AbsoluteGrothendieck.LevelTreeComparison (cj Op HasFiniteNormaliserOrbit)
open AbsoluteGrothendieck.LevelTreeComparison.Ba AbsoluteGrothendieck.LevelTreeComparison.MaximalProPQuotient AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.SufficientConditions
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  [TotallyDisconnectedSpace E]
  {π : E →* Γ} {k n : ℕ} {S : NodalGraphShape k n} {A : Grd π.ker S}

theorem le_NE_of_mem_ker_iff {B : Subgroup E} {D : Subgroup π.ker} (hc : ∀ d : π.ker, (d : E) ∈ B ↔ d ∈ D) : B ≤ ExtensionNormaliser π D :=
  fun e he => (MarkedGraphOfGroups.as_NE _ _).2 fun d => by
    rw [← hc, ← hc, MulAut.conjNormal_apply, B.mul_mem_cancel_right (B.inv_mem he), B.mul_mem_cancel_left he]

theorem graph_stabilizer_eq_top {B : Fin (S.r + 1) → Subgroup E} (hc : ∀ (w : Fin (S.r + 1)) (d : π.ker), (d : E) ∈ B w ↔ d ∈ A.D w)
    (hb : ∀ (b : GraphFlag k n) (γ : E), ∃ η ∈ B (S.vx b), π η = π γ ∧ η ∈ ExtensionNormaliser π (Cyc (A.y b))) : E1 A.gr = ⊤ := by
  refine top_le_iff.1 fun e _ => Subgroup.mem_iInf.2 fun b => ?_
  obtain ⟨η, h1, h2, h3⟩ := hb b e
  rw [← inv_mul_cancel_right e η]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_right (by rw [MonoidHom.mem_ker, map_mul, map_inv, h2, mul_inv_cancel]))
    (Subgroup.mem_sup_left ⟨le_NE_of_mem_ker_iff (hc _) h1, h3⟩)

def vertexToRestrictedKer {B : Subgroup E} {D : Subgroup π.ker} (hc : ∀ d : π.ker, (d : E) ∈ B ↔ d ∈ D) :
    D →* (π.comp B.subtype).ker :=
  ((π.ker.subtype.comp D.subtype).codRestrict B fun d => (hc _).2 d.2).codRestrict _ fun d => (d : π.ker).2
theorem vertexToRestrictedKer_continuous_bijective {B : Subgroup E} {D : Subgroup π.ker} (hc : ∀ d : π.ker, (d : E) ∈ B ↔ d ∈ D) :
    Continuous (vertexToRestrictedKer hc) ∧ Function.Bijective (vertexToRestrictedKer hc) :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _,
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun c : (π.comp B.subtype).ker => ((c : B) : E)) h)),
    fun z => ⟨⟨⟨((z : B) : E), z.2⟩, (hc _).1 (z : B).2⟩, rfl⟩⟩

theorem nsv_of_maxCyc_mem_cusp (hπ : Continuous π) {B : Subgroup E} (h1 : IsClosed (B : Set E)) {D : Subgroup π.ker}
    (hD : IsClosed (D : Set π.ker)) (hc : ∀ d : π.ker, (d : E) ∈ B ↔ d ∈ D) {m : ℕ} (z : Fin m → D)
    (h : ∀ c : D, HasFiniteConjClassOrbit (π.comp B.subtype) (vertexToRestrictedKer hc c) → MaxCyc (vertexToRestrictedKer hc c) → c ∈ Cusp z) : NodalDataConverse.NSv p π D z := by
  classical
  rintro c a1 a2 ⟨T, hT⟩
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isCompact
  have : CompactSpace B := isCompact_iff_compactSpace.1 h1.isCompact
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p (π := π.comp B.subtype) (hπ.comp continuous_subtype_val)
  let θ := MulEquiv.ofBijective _ (vertexToRestrictedKer_continuous_bijective hc).2
  refine a2 (h c ⟨T.image θ, fun γ c' e => ?_⟩ (MarkedGraphOfGroups.as_max θ (vertexToRestrictedKer_continuous_bijective hc).1 a1))
  obtain ⟨c', rfl⟩ := θ.surjective c'
  obtain ⟨w, w1, w2⟩ := hT γ (le_NE_of_mem_ker_iff hc γ.2) c' (congrArg Subtype.val e)
  exact ⟨θ w, Finset.mem_image_of_mem _ w1, conjProcyclic_map_mulEquiv θ (vertexToRestrictedKer_continuous_bijective hc).1 w2⟩

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
