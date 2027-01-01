import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys Cusp)
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
def DPl : Prop := ∀ (p : ℕ) [Fact p.Prime] (R : Type) [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R] (g n : ℕ) (a b : Fin g → R) (y : Fin n → R),
  p ≠ 2 → MarkSys p a b y → ProP p R → ∃ N : OpenSubgroup R, ∀ B ≤ N, ∃ M : OpenSubgroup R, (∀ z ∈ B, z ∈ Cusp y → z ∈ M) ∧ (∀ a ∈ B, ∀ z ∈ B, z ∈ M → a * z * a⁻¹ ∈ M) ∧
    ∃ a ∈ B, ∃ b ∈ B, a * b * a⁻¹ * b⁻¹ ∉ M
section
variable {Q R : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
theorem map_mem_cyc_of_continuous₂ (f : Q →* R) (c : Continuous f) {x z : Q} (m : z ∈ Cyc x) : f z ∈ Cyc (f x) := by
  have : Cyc x ≤ (Cyc (f x)).comap f := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers (f x)))) ((Subgroup.isClosed_topologicalClosure _).preimage c)
  exact this m
theorem conj_mem_cyc_conj₂ (g : Q) {x z : Q} (m : z ∈ Cyc x) : g * z * g⁻¹ ∈ Cyc (g * x * g⁻¹) := map_mem_cyc_of_continuous₂ (MulAut.conj g).toMonoidHom ((continuous_const.mul continuous_id).mul continuous_const) m
theorem cyc_inv_eq_cyc (x : Q) : Cyc x⁻¹ = Cyc x := by rw [Cyc, Cyc, Subgroup.zpowers_inv]
theorem mem_cyc_subtype_of_compact [T2Space Q] {D : Subgroup Q} [CompactSpace D] {x : D} {z : Q} (m : z ∈ Cyc x.1) : ∃ h : z ∈ D, (⟨z, h⟩ : D) ∈ Cyc x := by
  have : Cyc x.1 ≤ (Cyc x).map D.subtype := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 ⟨x, Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers x), rfl⟩)
    ((Subgroup.isClosed_topologicalClosure _).isCompact.image continuous_subtype_val).isClosed
  obtain ⟨w, hw, rfl⟩ := this m
  exact ⟨w.2, hw⟩
variable [CompactSpace Q] [TotallyDisconnectedSpace Q]
theorem proP_subgroup_of_index_pow {p : ℕ} [Fact p.Prime] (pr : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) (D : Subgroup Q) : ProP p D := by
  intro N o _
  obtain ⟨W, oW, e⟩ := isOpen_induced_iff.1 o
  obtain ⟨K, hK⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oW (show (1 : Q) ∈ W from (Set.ext_iff.1 e 1).2 N.one_mem)
  obtain ⟨c, hc⟩ := pr K.toOpenSubgroup
  have le : K.toSubgroup.subgroupOf D ≤ N := fun x hx => (Set.ext_iff.1 e x).1 (hK hx)
  have d : N.index ∣ p ^ c := (Subgroup.index_dvd_of_le le).trans (hc ▸ Subgroup.relIndex_dvd_index_of_normal _ _)
  exact ((Nat.dvd_prime_pow Fact.out).1 d).imp fun _ h => h.2
theorem exists_openSubgroup_cutting_out (D : Subgroup Q) (M : OpenSubgroup D) : ∃ U : OpenSubgroup Q, ∀ z : D, z.1 ∈ U ↔ z ∈ M := by
  obtain ⟨W, oW, e⟩ := isOpen_induced_iff.1 M.isOpen'
  obtain ⟨K, hK⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oW (show (1 : Q) ∈ W from (Set.ext_iff.1 e 1).2 M.one_mem)
  refine ⟨⟨M.toSubgroup.map D.subtype ⊔ K.toSubgroup, Subgroup.isOpen_mono le_sup_right K.isOpen'⟩, fun z => ⟨fun h => ?_, fun h => Subgroup.mem_sup_left ⟨z, h, rfl⟩⟩⟩
  obtain ⟨_, ⟨c, mc, rfl⟩, n, mn, e'⟩ := Subgroup.mem_sup_of_normal_right.1 h
  have m1 : c⁻¹ * z ∈ M := (Set.ext_iff.1 e (c⁻¹ * z)).1 (hK (by
    have : (c⁻¹ * z : D).1 = n := by rw [Subgroup.coe_mul, ← e']; simp
    rw [this]; exact mn))
  simpa using M.mul_mem mc m1
end
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
