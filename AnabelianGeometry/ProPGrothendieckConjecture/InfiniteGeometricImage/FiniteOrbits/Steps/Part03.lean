import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Lemmas
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.ConjugatingElement

noncomputable section
namespace ProPGrothendieck.SO.FiniteOrbits₃
open Filter Topology MulAut Multiplicative AbsoluteGrothendieck AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalSurfaceGroup ProPGrothendieck.SO.M ProPGrothendieck.SO.C ProPGrothendieck.SO.U
theorem graphOfOrthogonalFamily_holds : FiniteOrbits₃.GraphOfOrthogonalFamily := by
  rintro p _ Y S ⟨a₀, h₀⟩ n1 og
  have hP := proP_surfaceGroup Y
  have hM := isProPSurfaceGroup_surfaceSystem_top Y.sf
  obtain ⟨k, G, k0, gd, rg, hc⟩ := exists_graphOfGroups_edges_roots (S := {b | ∃ a ∈ S, ∃ f, f * a * f⁻¹ = b}) ⟨_, a₀, h₀, 1, rfl⟩ (fun ⟨a, u, f, e⟩ => n1 ((conj_eq_one_iff.1 e : a = 1) ▸ u))
    (by rintro _ ⟨a, u, f, rfl⟩ _ ⟨b, v, g, rfl⟩; exact orthogonal_conj_left f (k_or g⁻¹ (by simpa [mul_assoc] using og a u b v))) (by rintro t _ ⟨a, u, f, rfl⟩; exact ⟨a, u, t * f, by group⟩)
  refine ⟨k, G, k0, gd, rg, fun x xs => ?_, fun i => let ⟨m, _, ⟨a, u, f, e⟩, w⟩ := (hc _).2 ⟨i, conjCyc_refl₂ _⟩; ⟨m, a, u, f, e ▸ w⟩, fun E _ _ _ α c _ fo => ?_⟩
  · obtain ⟨z, z1, z2⟩ := (malnormal_main p Y.Q Y.g _ _ hP hM).1 x fun e => n1 (e ▸ xs)
    obtain ⟨e, t, ht⟩ := (hc z).1 ⟨z1, x, ⟨x, xs, 1, by simp⟩, z2⟩
    exact ⟨e, t⁻¹, by simpa [mul_assoc] using conj_mem_cyc_conj_of_mem₂ t⁻¹ (ht.le z2)⟩
  obtain ⟨I, h⟩ := exists_isIntersectionPairingFamily intersection_numbers_exist Y
  obtain ⟨l, l', cf, cg, o⟩ := ProPGrothendieck.FinitelyGeneratedFields.et_ex_one (p := p) Y.sf
  have uq : ∀ {s : MulAut Y.Q} {u v}, HasMultiplier₂ s u → HasMultiplier₂ s v → u = v := fun a b => Units.ext (by simpa [o] using (a.2 l l' cf cg).symm.trans (b.2 l l' cf cg))
  choose u hm using fun e => exists_hasMultiplier_of_continuous h (k := α e) (c.comp (Continuous.prodMk_right e))
  let u' : E →* ℤ_[p]ˣ := .mk' u fun a b => uq (hm _) (map_mul α a b ▸ multiplier_Hm_mul (hm a) (hm b))
  refine (W.eventually_preserves_graph hP c (W.continuous_multiplier (u := u') c hm) Y.odd gd ((eventually_all.2 fun i => eventually_conjCyc_of_finiteOrbit c (gd.2.1.1 i).1 (gd.2.1.1 i).1.1 (self_mem_cyc₆ _) (fo i)).mono fun e f => ?_)).mono fun e t v w => uq (hm e) w ▸ t
  obtain ⟨w, J, nb⟩ := nodal_tree_functoriality p Y.odd _ _ _ _ _ _ _ _ k k G G (α e) hP hM hM gd gd (hm e).1 (fun i => ⟨i, f i⟩) fun i => ⟨i, f i⟩
  have b : ProPGrothendieck.om p (α e ∘ Y.a) (α e ∘ Y.b) l l' = w * ProPGrothendieck.om p Y.a Y.b l l' := nodal_link_theorem p Y.odd _ _ _ _ k G _ w J hP hM gd (hm e).1 nb (fun z => (l z).toAdd) (fun z => (l' z).toAdd) ⟨cf.continuousOn, by simp⟩ ⟨cg.continuousOn, by simp⟩
  rw [(hm e).2 l l' cf cg, o, mul_one, mul_one] at b
  exact ⟨J, (·.elim0), b ▸ nb⟩
end ProPGrothendieck.SO.FiniteOrbits₃
