import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Defs
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.LargestUnramifiedQuotient
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.FieldsBelowCurve
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CurveSurfaceGroup AbsoluteGrothendieck.ClosedSurfaceTowers.Cv IntermediateField CurvesBelowTowersStatements
open AbsoluteGrothendieck.L0 (Qb)
theorem isProPSurfaceGroup_of_presentation_no_punctures {p : ℕ} {F : Type} [Group F] [TopologicalSpace F] {g : ℕ} {a b : Fin g → F} {x : Fin 0 → F} (hg : 2 ≤ g)
    (h : CurveSurfaceGroup.Pre p a b x) : IsProPSurfaceGroup p a b := by
  refine ⟨hg, (rel_nil_eq_prod_commutators a b x).symm.trans h.1, fun P _ _ hP α β hr => ?_⟩
  obtain ⟨t, ⟨h0, ha, hb, -⟩, hu⟩ := h.2 P hP α β Fin.elim0 ((rel_nil_eq_prod_commutators α β _).trans hr)
  exact ⟨t, ⟨h0, funext ha, funext hb⟩, fun t1 ⟨k0, ka, kb⟩ => hu t1 ⟨k0, congrFun ka, congrFun kb, fun c => c.elim0⟩⟩
section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {M L : IntermediateField K Ω}
theorem normal_map_comap_geometric (hML : M ≤ L) (r : Ge L →* Ge M) (hr : ∀ s x, (r s).1 x = s.1 x) (N : Subgroup (Ge M))
    (hN : (N.map (Ge M).subtype).Normal) : ((N.comap r).map (Ge L).subtype).Normal := ⟨by
  rintro _ ⟨t, ht, rfl⟩ s
  let s' : Ω ≃ₐ[M] Ω := { s.toRingEquiv with commutes' := fun c => s.commutes ⟨c.1, hML c.2⟩ }
  obtain ⟨u, hu, e⟩ := hN.conj_mem _ ⟨r t, ht, rfl⟩ s'
  refine ⟨⟨_, (Ge_normal₃ L).conj_mem _ t.2 s⟩, ?_, rfl⟩
  suffices h : r ⟨_, (Ge_normal₃ L).conj_mem _ t.2 s⟩ = u from show r _ ∈ N from h ▸ hu
  refine Subtype.ext (AlgEquiv.ext fun x => ?_)
  rw [hr]
  refine Eq.trans ?_ (DFunLike.congr_fun e x).symm
  show s (t.1 (s.symm x)) = s ((r t).1 (s.symm x))
  rw [hr]⟩
end
end ProPGrothendieck
