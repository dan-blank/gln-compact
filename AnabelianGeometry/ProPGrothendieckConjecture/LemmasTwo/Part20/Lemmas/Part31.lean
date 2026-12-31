import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part21
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Lemmas
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.FormValues

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Filter Topology Multiplicative AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups ProPGrothendieck.CuspidalExtension ProPGrothendieck.SO ProPGrothendieck.SO.M ProPGrothendieck.SO.C ProPGrothendieck.SO.U ProPGrothendieck.SO.FiniteOrbits₃
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
theorem ne_of (uv : IR.UV) (fn : VirtuallySolubleAction.FiniteOrbitOfAllLayers) (ls : MembersOnDeepLayers) (la : LA) (k4 : K4) (nf : CurveAtEachPlace.NoFiniteOrbit) : CurveAtEachPlace.NoEdge₂ := by
  intro p _ Y k G k0 gd rg K Ω E _ _ _ _ _ _ _ _ X ι α ea eb hα lx lc
  have c : Continuous fun z : E × Y.Q => α z.1 z.2 := (X.j.continuous.isClosedEmbedding X.inj).isInducing.continuous_iff.2 
    (((continuous_fst.mul (X.j.continuous.comp continuous_snd)).mul continuous_fst.inv).congr fun z => (hα _ _).symm)
  have i : MulAut.conj.range ≤ α.range := by rintro _ ⟨q, rfl⟩; exact ⟨X.j q, MulEquiv.ext fun y => X.inj (by simp [hα])⟩
  have cP : ∀ s ∈ α.range, Continuous s := by rintro _ ⟨e, rfl⟩; exact c.comp (Continuous.prodMk_right e)
  have as {T} (t : IR.ForallSurfaceGroupAutomorphisms T) : T p Y.Q MulAut.conj.range := t p Y.Q Y.g Y.a Y.b _ Y.odd (proP_surfaceGroup Y) Y.sf le_rfl (by rintro _ ⟨q, rfl⟩; exact ⟨continuous_mulAut_conj₃ q, fun l m _ _ => by simp [om]⟩)
  have z1 := (gd.2.1.1 ⟨0, k0⟩).1.1
  obtain ⟨N, hN⟩ := la p Y k G k0 gd rg
  obtain ⟨M, hM⟩ := as fn _ i cP _ ⟨z1, fun U n cr m => by
    obtain ⟨O, o, b⟩ := ls p Y k G k0 gd rg K Ω E X ι α ea eb hα lx lc (N ⊓ ⟨U, cr.1⟩) (G.vt ⟨0, k0⟩)
    obtain ⟨r, w⟩ := hN O (o.trans inf_le_left)
    obtain ⟨A, a, w⟩ := w ⟨0, k0⟩
    obtain ⟨h, x, χ, u⟩ := as uv _ O.isOpen
    have le : O.toSubgroup ≤ U := o.trans inf_le_right
    obtain ⟨j, j0, -, t⟩ := O.toSubgroup.exists_pow_mem_of_index_ne_zero (have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen; Subgroup.index_ne_zero_of_finite) (G.c ⟨0, k0⟩ ^ n)
    replace w := w ⟨t, pow_mem (pow_mem (self_mem_cyc₆ _) n) j⟩
    obtain ⟨P, p1, p2, p3⟩ := k4 p Y k G k0 gd rg _ h x χ u r (O.toSubgroup ⊓ G.D (G.vt ⟨0, k0⟩)) ⟨G.vt ⟨0, k0⟩, 1, congrArg _ (by ext; simp)⟩ E α c i b A a _ ⟨w.1, t, w.2⟩
    refine ⟨P, p1, p2, fun s q => ⟨(Ke_of_Cr cr (cP s (p1 q))).2, fun l l' v v' => mul_left_cancel₀ (a := (j * j : ℤ_[p])) (by simpa using j0.ne') ?_⟩⟩
    have := (p3 s q).2 _ _ (Ho_indicator_of_isHom O.isOpen (isHom_of_Ho_of_le v le)) (Ho_indicator_of_isHom O.isOpen (isHom_of_Ho_of_le v' le))
    have t' := ((p3 s q).1 _).2 t
    have m' := ((Ke_of_Cr cr (cP s (p1 q))).2 _).2 m
    simp only [Set.indicator_of_mem (show _ ∈ (O.toSubgroup : Set Y.Q) from t), Set.indicator_of_mem (show _ ∈ (O.toSubgroup : Set Y.Q) from t')] at this
    rw [map_pow s _ j, u_n v m, u_n v' m, u_n v m', u_n v' m'] at this
    simp only [nsmul_eq_mul] at this
    linear_combination this⟩
  exact z1 (nf p Y k G k0 gd rg K Ω E X ι α ea eb hα lx lc _ ((isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : E)) (P := fun e q => (α e q)⁻¹ * q ∈ M) fun q _ =>
    ((c.inv.mul continuous_snd).tendsto' _ 1 (by simp)).eventually_mem M.mem_nhds_one).mono fun e t => hM _ ⟨e, rfl⟩ fun q => t q trivial))
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
