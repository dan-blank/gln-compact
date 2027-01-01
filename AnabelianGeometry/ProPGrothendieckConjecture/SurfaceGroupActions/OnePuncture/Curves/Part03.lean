import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.NormalClosureDefs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.InnerAutomorphisms
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.VertexCurves.MarkedSystems
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GraphBijection.CorrespondingFlag

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter
theorem crossedProduct_WE_of_Wg {p : ℕ} [Fact p.Prime] {Q E E' : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E']
    [TotallyDisconnectedSpace E'] {Γ : Subgroup (padicAbsGaloisGroup p)} (π : E' →* Γ) (φ : Q ≃* π.ker) (m : E →* E') (κ : E → Q → Q) (r : E → padicAbsGaloisGroup p) (h1 : Continuous φ) (h2 : Continuous φ.symm)
    (om : IsOpenMap m) (hr : ∀ e, (π (m e)).1 = r e) (hk : ∀ e q, (φ (κ e q) : E') = m e * φ q * (m e)⁻¹) (w : HasWeightsZeroOneAlong p κ r Set.univ) : CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π := by
  intro V oV ψ hψ
  let O : OpenSubgroup Q := ⟨V.comap φ.toMonoidHom, oV.preimage h1⟩
  let t : V → O := fun v => ⟨φ.symm v, show φ (φ.symm v) ∈ V by simp⟩
  let f : O →* Multiplicative ℂ_[p] := MonoidHom.mk' (fun u => .ofAdd (ψ ⟨φ u, u.2⟩)) fun a b => by
    rw [← ofAdd_add, ← hψ.2]; congr 2; exact Subtype.ext (map_mul φ a.1 b.1)
  have e : LinearMap.funLeft ℂ_[p] ℂ_[p] t (fun u => (f u).toAdd) = ψ := funext fun v => congrArg ψ (Subtype.ext (φ.apply_symm_apply v))
  rw [← e]
  refine Submodule.mem_comap.1 ((Submodule.span_le.2 ?_ : _ ≤ Submodule.comap _ _) (w O f (hψ.1.comp ((h1.comp continuous_subtype_val).subtype_mk _))))
  rintro χ ⟨c, a, n, hn, ev⟩
  obtain ⟨W, hW, eW⟩ := isOpen_induced_iff.1 oV
  have mW : ∀ y : π.ker, y.1 ∈ W ↔ y ∈ V := fun y => Set.ext_iff.1 eW y
  have nb := inter_mem (hW.mem_nhds ((mW 1).2 V.one_mem)) (map_one m ▸ om.image_mem_nhds ev)
  obtain ⟨T, sT, oT, uT⟩ := mem_nhds_iff.1 nb
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oT uT
  refine Submodule.subset_span ⟨⟨c.comp ((h2.comp continuous_subtype_val).subtype_mk _), fun u v => (congrArg χ (Subtype.ext (map_mul φ.symm u.1 v.1))).trans (a (t u) (t v))⟩,
    n, N.toSubgroup, by omega, N.isOpen, fun x hx u y hy => ?_⟩
  obtain ⟨-, s, hs, rfl⟩ := sT (hN hx)
  have k : y * u.1⁻¹ ∈ V := (mW _).1 (sT (hN (show _ ∈ N.toSubgroup by
    simpa [hy, mul_assoc] using N.toSubgroup.mul_mem hx (N.isNormal'.conj_mem _ (N.toSubgroup.inv_mem hx) u.1.1)))).1
  have k' : y ∈ V := by simpa using V.mul_mem k u.2
  refine ⟨k', ?_⟩
  rw [zpow_natCast, hr]
  exact hs trivial (t u) (t ⟨y, k'⟩) (φ.symm_apply_eq.2 (Subtype.ext (by rw [hk, hy]; simp [t])))
end ProPGrothendieck.SurfaceGroupOuterActions.K
