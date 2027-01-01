import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.EdgeGroupDefs
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.LocalConverse
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FamilyTower
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.TowerTheorems
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.EquivariantDescent
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.TowerAssembly
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.SpanOverGeneralPoint
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.Main
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.WeightsOfDouble.RationalCoordinates
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.NormaliserFiniteConjugates
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.Fibres
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part07
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FixedField
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.EqualGenusRamification
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.LevelGenus
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.LevelActionKernel
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.CurveTower
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.QuotientTower
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.TwistedConstants
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.ExtensionAndLimit
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.EquivariantFixedFields
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.QuotientActionSubgroup
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.OpenKernel
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.VertexModel
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.VertexFieldOfDefinition
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.PlacesBaseChange

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SenTheoryCharts (Qb)
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
section
variable {Q E : Type} [Group Q] [Group E] {j : Q →* E} {κ : E →* MulAut Q} (hi : Function.Injective j) (hκ : ∀ e q, j (κ e q) = e * j q * e⁻¹)
include hi hκ
theorem mem_normalizer_map_iff (D : Subgroup Q) (e : E) : e ∈ Subgroup.normalizer (D.map j : Set E) ↔ ∀ d, d ∈ D ↔ κ e d ∈ D := by
  have m : ∀ d, j d ∈ D.map j ↔ d ∈ D := fun d => Subgroup.mem_map_iff_mem hi
  rw [Subgroup.mem_normalizer_iff]
  refine ⟨fun h d => by rw [← m, h, ← hκ, m], fun h x => ⟨?_, fun ⟨d, a, b⟩ => ⟨κ e⁻¹ d, (h _).2 (by simpa using a), by rw [hκ, b]; group⟩⟩⟩
  rintro ⟨d, a, rfl⟩
  exact ⟨_, (h d).1 a, hκ e d⟩
theorem vertexGroup_normalizer_spec [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] (hj : Continuous j)
    {p : ℕ} [Fact p.Prime] {k n : ℕ} (G : CuspidalGraphOfGroups Q k n) (v) (hD : IsClosed (G.D v : Set Q)) (rg : G.Rig) (nat : ∀ e, ∃ (u : ℤ_[p]ˣ) (I : _), G.NatBy p G (κ e) u I) (N : Subgroup E)
    (hN : N = Subgroup.normalizer ((G.D v).map j : Set E)) : IsClosed (N : Set E) ∧ (∀ q, j q ∈ N ↔ q ∈ G.D v) ∧ IsOpen ((N ⊔ j.range : Subgroup E) : Set E) ∧
      ∀ e ∈ N, ∀ x y : G.D v, y.1 = κ e x → x ∈ ⋃₀ VertexEdgeMarkGroups G v → y ∈ ⋃₀ VertexEdgeMarkGroups G v := by
  have nm : ∀ e, e ∈ N ↔ _ := hN ▸ mem_normalizer_map_iff hi hκ (G.D v)
  have ck := wd_orb j κ hj hi hκ
  have ce : ∀ d, Continuous fun e => κ e d := fun d => ck.comp (.prodMk_left d)
  have kj : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun z => hi (by rw [hκ, MulAut.conj_apply, map_mul, map_mul, map_inv])
  have rig := rg.1
  have cl : IsClosed (N : Set E) := by
    have : (N : Set E) = ⋂ d ∈ G.D v, (fun e => κ e d) ⁻¹' G.D v ∩ (fun e => κ e⁻¹ d) ⁻¹' G.D v := by
      ext e
      simp only [SetLike.mem_coe, nm, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun h d a => ⟨(h d).1 a, (h _).2 (by simpa using a)⟩, fun h d => ⟨fun a => (h d a).1, fun a => by simpa using (h _ a).2⟩⟩
    rw [this]
    exact isClosed_biInter fun d _ => (hD.preimage (ce d)).inter (hD.preimage ((ce d).comp continuous_inv))
  have no : j.range.Normal := ⟨by rintro _ ⟨q, rfl⟩ e; exact ⟨_, hκ e q⟩⟩
  refine ⟨cl, fun q => ⟨fun m => (rig v v q fun d hd => ((nm _).1 m _).2 (by simpa [kj, mul_assoc] using hd)).2, fun m => hN ▸ Subgroup.le_normalizer ⟨q, m, rfl⟩⟩, ?_, fun e m x y hy ⟨H, h1, h2⟩ => ?_⟩
  · choose u I f hf _ using nat
    refine NodalFibres.isOpen_of_isClosed_of_finite_cosets _ ?_ (fun e => (I e).σ v) fun a b e => ?_
    · rw [Subgroup.mul_normal]
      exact (cl.isCompact.mul (isCompact_range hj)).isClosed
    · have : a⁻¹ * j (f a v * (f b v)⁻¹) * b ∈ N := (nm _).2 fun d => by
        rw [hf b v, hf a v, e]; simp [kj, mul_assoc]
      rw [show a⁻¹ * b = a⁻¹ * j (f a v * (f b v)⁻¹) * b * (b⁻¹ * (j (f a v * (f b v)⁻¹))⁻¹ * b⁻¹⁻¹) by group]
      exact mul_mem (Subgroup.mem_sup_left this) (Subgroup.mem_sup_right (no.1 _ (inv_mem ⟨_, rfl⟩) _))
  rcases h1 with rfl | ⟨c, rfl, d, hd, rfl⟩
  · exact ⟨_, .inl rfl, Subtype.ext (by rw [hy, show x = 1 from h2]; simp)⟩
  obtain ⟨u, I, f, n1, n2⟩ := nat e
  replace m := (nm e).1 m
  obtain ⟨r1, r2⟩ := rig _ _ (f (G.vx c)) fun d hd => by simpa using (n1 _ (κ e⁻¹ d)).1 ((m _).2 (by simpa using hd))
  obtain ⟨s, s1, s2⟩ := n2 c
  rw [← r1] at r2 s1
  refine ⟨_, .inr ⟨I.τ c, (I.hvx c).trans r1.symm, κ e d * (f (G.vx c) * s), mul_mem ((m d).1 hd) (mul_mem r2 s1), rfl⟩, ?_⟩
  have := MarkedGraphOfGroups.cyc_eq_of_padicPower_unit (MarkedGraphOfGroups.padicPower_conj (κ e d * (f (G.vx c) * s)) s2)
  change y.1 ∈ Cyc _
  rw [← this, hy]
  simpa [mul_assoc] using map_mem_cyc_map₄ (κ e) (ck.comp (.prodMk_right e)) h2
end
end ProPGrothendieck.MarkedSurfaceGroups
