import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Statements.FiniteOrbit
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.ClassStabilizer
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.GraphOfGroups

noncomputable section
namespace ProPGrothendieck.SO.FiniteOrbits₃
open Filter Topology MulAut Multiplicative AbsoluteGrothendieck AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalSurfaceGroup ProPGrothendieck.SO.M ProPGrothendieck.SO.C ProPGrothendieck.SO.U
section
variable {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {α : E →* MulAut Q}
theorem k_ev {H : Subgroup E} (c : IsClosed (H : Set E)) : (∀ᶠ e in 𝓝 1, e ∈ H) ↔ H.index ≠ 0 :=
  ⟨fun h => have := H.quotient_finite_of_isOpen (H.isOpen_of_mem_nhds h); H.index_ne_zero_of_finite, fun h => have : H.FiniteIndex := ⟨h⟩; (H.isOpen_of_isClosed_of_finiteIndex c).mem_nhds H.one_mem⟩
variable (c : Continuous fun z : E × Q => α z.1 z.2)
include c
theorem k_H (x) : ∃ H : Subgroup E, (HasFiniteCyclicOrbit α x ↔ H.index ≠ 0) ∧ ∀ e, e ∈ H ↔ ∃ q, α e x ∈ Cyc (q * x * q⁻¹) := by
  obtain ⟨H, a, b⟩ := mk_H c x (O := ⊤) isClosed_univ fun _ _ _ => trivial
  replace b : ∀ e, e ∈ H ↔ ∃ q, α e x ∈ Cyc (q * x * q⁻¹) := by simpa [mem_cyc_conj_iff₅] using b
  exact ⟨H, (eventually_congr (.of_forall b)).symm.trans (k_ev a), b⟩
theorem k_C (D : Subgroup Q) : ∃ H : Subgroup E, (IsLocallyInnerOn α D ↔ H.index ≠ 0) ∧ ∀ e, e ∈ H ↔ ∃ f, ∀ d ∈ D, α e d = f * d * f⁻¹ := by
  let H : Subgroup E := ⟨⟨⟨{e | ∃ f, ∀ d ∈ D, α e d = f * d * f⁻¹}, fun {x _} ⟨f, i⟩ ⟨g, j⟩ => ⟨α x g * f, fun d o => by simp [i d o, j d o, mul_assoc]⟩⟩, 1, by simp⟩,
    fun {x} ⟨f, i⟩ => ⟨α x⁻¹ f⁻¹, fun d o => (α x).injective (by simp [i d o, mul_assoc])⟩⟩
  refine ⟨H, k_ev (H := H) ?_, fun _ => .rfl⟩
  convert isClosedMap_fst_of_compactSpace _ (isClosed_biInter (s := D) (f := fun d => {z : E × Q | α z.1 d = z.2 * d * z.2⁻¹}) fun d _ => isClosed_eq (c.comp (continuous_fst.prodMk continuous_const)) (by fun_prop)) using 1
  exact Set.ext fun e => by simp [H]
theorem finiteOrbit_apply_of_mem_normalizer {s} (n : s ∈ Subgroup.normalizer (α.range : Set (MulAut Q))) (cs : Continuous s) {x} (h : HasFiniteCyclicOrbit α x) : HasFiniteCyclicOrbit α (s x) := by
  obtain ⟨H, a, b⟩ := k_H c x
  obtain ⟨H', a', b'⟩ := k_H c (s x)
  choose σ hσ using fun e => (n (s⁻¹ * α e * s)).2 ⟨e, by group⟩
  have := Subgroup.fintypeOfIndexNeZero (a.1 h)
  have := Finite.of_injective (fun z : E ⧸ H' => (σ z.out : E ⧸ H)) fun y z o => by
    obtain ⟨q, w⟩ := (b _).1 (QuotientGroup.eq.1 o)
    exact y.out_eq'.symm.trans ((QuotientGroup.eq.2 ((b' _).2 ⟨s q, by simpa [hσ] using map_mem_cyc_map s.toMonoidHom cs w⟩)).trans z.out_eq')
  exact a'.2 H'.index_ne_zero_of_finite
theorem finiteOrbit_conj_iff (i : conj.range ≤ α.range) (f : Q) {x} : HasFiniteCyclicOrbit α (f * x * f⁻¹) ↔ HasFiniteCyclicOrbit α x :=
  have k := fun f x => finiteOrbit_apply_of_mem_normalizer c (Subgroup.le_normalizer (i ⟨f, rfl⟩)) (continuous_mulAut_conj₃ f) (x := x)
  ⟨fun h => by simpa [mul_assoc] using k f⁻¹ _ h, k f x⟩
end
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
theorem cyc_eq_of_maxCyc_of_mem₃ {c c' d : Y.Q} (m : MaxCyc c) (m' : MaxCyc c') (n : d ≠ 1) (h : d ∈ Cyc c) (h' : d ∈ Cyc c') : Cyc c' = Cyc c := by
  have e : d * c' = c' * d := closure_minimal (t := {z | z * c' = c' * z}) (by rintro _ ⟨k, rfl⟩; exact (Commute.zpow_self c' k).eq) (isClosed_eq (by fun_prop) (by fun_prop)) h'
  have := cyc_le_cyc_of_mem ((malnormal_main p Y.Q Y.g _ _ (proP_surfaceGroup Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf)).2.1 c c' d m n h (by rwa [← e, mul_inv_cancel_right]))
  exact le_antisymm this (m'.2 _ this)
theorem maxCyc_map_mulAut {s : MulAut Y.Q} (cs : Continuous s) {c} (m : MaxCyc c) : MaxCyc (s c) := maxCyc_map_of_continuous_inverse s.toMonoidHom s⁻¹.toMonoidHom cs (continuous_inv_mulAut_of_t2 cs) (by simp) (by simp) m
theorem orthogonal_map_mulAut {s : MulAut Y.Q} (cs : Continuous s) {a b} (o : Og a b) : Og (s a) (s b) := fun O cr g i => by
  obtain ⟨I, h⟩ := exists_isIntersectionPairingFamily intersection_numbers_exist Y
  obtain ⟨q, w⟩ := exists_hasMultiplier_of_continuous h cs
  simpa [pairing_zero_iff h cr.1] using ((h O cr.1).2.2.1 _ q w (Ke_of_Cr cr w.1) _ _).trans (mul_eq_zero_of_right _ ((pairing_zero_iff h cr.1).1 (o O cr (s⁻¹ g) i)))
theorem k_or {a b : Y.Q} (f) (o : Og a (f * b * f⁻¹)) : Og a b := fun O cr g i => by
  have := o O cr (g * f⁻¹) i
  rw [conj_pow] at this
  simpa [mul_assoc] using this
theorem orthogonal_conj_left {a b : Y.Q} (f) (o : Og a b) : Og (f * a * f⁻¹) b := k_or f (orthogonal_map_mulAut (s := conj f) (continuous_mulAut_conj₃ f) o)
variable {E : Type} [Group E] [TopologicalSpace E] {α : E →* MulAut Y.Q} (c : Continuous fun z : E × Y.Q => α z.1 z.2)
include c
theorem eventually_conjCyc_of_finiteOrbit {a z} (m : MaxCyc z) (n : a ≠ 1) (h : a ∈ Cyc z) (f : HasFiniteCyclicOrbit α a) : ∀ᶠ e in 𝓝 1, ConjCyc z (α e z) := f.mono fun e ⟨q, w⟩ =>
  have ce := c.comp (Continuous.prodMk_right e)
  ⟨q, cyc_eq_of_maxCyc_of_mem₃ (maxCyc_conj_of_maxCyc q m) (maxCyc_map_mulAut ce m) ((α e).map_ne_one_iff.2 n) (cyc_le_cyc_of_mem (conj_mem_cyc_conj_of_mem₂ q h) w) (map_mem_cyc_map (α e).toMonoidHom ce h)⟩
end ProPGrothendieck.SO.FiniteOrbits₃
