import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.TreeOrbitStatements

noncomputable section
namespace ProPGrothendieck.SO.M
open Filter Topology
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
variable {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
theorem mk_mp {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] (f : Q →* P) (c : Continuous f) {x z : Q} {y} (h : f x ∈ Cyc y) (m : z ∈ Cyc x) : f z ∈ Cyc y :=
  Subgroup.topologicalClosure_minimal _ (t := (Cyc y).comap f) (Subgroup.zpowers_le.2 h) ((Subgroup.isClosed_topologicalClosure _).preimage c) m
theorem self_mem_cyc₆ (x : Q) : x ∈ Cyc x := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers x)
theorem mem_cyc_conj_iff₅ {x z q : Q} : z ∈ Cyc (q * x * q⁻¹) ↔ q⁻¹ * z * q ∈ Cyc x := ⟨fun h => by
  simpa using mk_mp (MulAut.conj q⁻¹).toMonoidHom (show Continuous fun y => q⁻¹ * y * q⁻¹⁻¹ by fun_prop) (y := x) (by simpa [mul_assoc] using self_mem_cyc₆ x) h, fun h => by
  simpa [mul_assoc] using mk_mp (MulAut.conj q).toMonoidHom (show Continuous fun y => q * y * q⁻¹ by fun_prop) (self_mem_cyc₆ _) h⟩
variable [CompactSpace Q] [T2Space Q]
variable [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {α : E →* MulAut Q} (c : Continuous fun z : E × Q => α z.1 z.2) (x : Q) {O : Subgroup Q}
omit [T2Space Q] in
theorem mk_cl (o : IsClosed (O : Set Q)) (t) : IsClosed {y | ∃ q ∈ O, (t * q)⁻¹ * y * (t * q) ∈ Cyc x} := by
  convert isClosedMap_fst_of_compactSpace _ ((o.preimage continuous_snd).inter ((Subgroup.isClosed_topologicalClosure (.zpowers x)).preimage (show Continuous fun z : Q × Q => (t * z.2)⁻¹ * z.1 * (t * z.2) by fun_prop))) using 1
  exact Set.ext fun y => ⟨fun ⟨q, a⟩ => ⟨(y, q), a, rfl⟩, fun ⟨z, a, e⟩ => ⟨z.2, e ▸ a⟩⟩
include c
theorem mk_H (o : IsClosed (O : Set Q)) (k : ∀ e, ∀ q ∈ O, α e q ∈ O) : ∃ H : Subgroup E, IsClosed (H : Set E) ∧ ∀ e, e ∈ H ↔ ∃ q ∈ O, q⁻¹ * α e x * q ∈ Cyc x := by
  have cl : IsClosed {e | ∃ q ∈ O, q⁻¹ * α e x * q ∈ Cyc x} := by simpa using (mk_cl x o 1).preimage (c.comp (continuous_id.prodMk (continuous_const (y := x))))
  let S : Submonoid E := ⟨⟨{e | ∃ q ∈ O, q⁻¹ * α e x * q ∈ Cyc x}, fun {a b} ⟨q, u, v⟩ ⟨r, s, t⟩ => ⟨α a r * q, mul_mem (k _ _ s) u, by
    simpa [mul_assoc] using mem_cyc_conj_iff₅.1 (mk_mp (α a).toMonoidHom (c.comp (continuous_const.prodMk continuous_id)) (mem_cyc_conj_iff₅.2 v) t)⟩⟩, 1, one_mem _, by simpa using self_mem_cyc₆ x⟩
  exact ⟨⟨S, fun {e} m => cl.mem_of_mapClusterPt (zpow_neg_one e ▸ mapClusterPt_self_zpow_atTop_pow e (-1)) (.of_forall (pow_mem (show e ∈ S from m)))⟩, cl, fun _ => .rfl⟩
end ProPGrothendieck.SO.M
