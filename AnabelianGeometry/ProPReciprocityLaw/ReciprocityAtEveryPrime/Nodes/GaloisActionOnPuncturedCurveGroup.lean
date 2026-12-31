import AnabelianGeometry.ProPReciprocityLaw.Descent.Germs
import AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.PuncturedCurvesAndGraphsOfGroups

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.PuncturedCurve
open Filter Topology

variable {p : ℕ} [Fact p.Prime] {D J : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] {z : J → D}
  (C : PuncturedCurve p z) (U : OpenNormalSubgroup D)

theorem continuous_act_prod : Continuous fun a : C.E × D => C.act a.1 a.2 := by
  have := C.isClosedEmbedding.continuous
  simp only [C.isClosedEmbedding.isEmbedding.continuous_iff, Function.comp_def, C.incl_act]
  fun_prop

theorem continuous_act (e : C.E) : Continuous (C.act e) := C.continuous_act_prod.comp (.prodMk_right e)

@[simp] theorem act_incl (x : D) : C.act (C.incl x) = MulAut.conj x :=
  MulEquiv.ext fun y => C.isClosedEmbedding.injective (by simp [C.incl_act])

theorem lift_smul (e : C.E) (x : D) (y : C.F) : C.lift e (x • y) = C.act e x • C.lift e y := by
  simp [← C.lift_incl, C.incl_act]

theorem isOpen_stabilizer (y : C.F) : IsOpen (MulAction.stabilizer D y : Set D) :=
  Subgroup.isOpen_of_mem_nhds _ (g := 1) <|
    ((C.isClosedEmbedding.continuous.tendsto' 1 1 C.incl.map_one).eventually (C.eventually_lift_eq y)).mono
      fun x h => (C.lift_incl x y).symm.trans h

theorem act_mem_cuspidal (e : C.E) {x : D} (h : x ∈ cuspidal z) : C.act e x ∈ cuspidal z := by
  obtain ⟨j, γ, h⟩ := h
  obtain ⟨δ, hδ⟩ := C.act_cusp e j
  have : procyclicSubgroup (z j) ≤ (procyclicSubgroup (z j)).comap (MulAut.conj δ⁻¹ * C.act e).toMonoidHom :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (by simpa using hδ))
      (isClosed_closure.preimage ((IsTopologicalGroup.continuous_conj δ⁻¹).comp (C.continuous_act e)))
  exact ⟨j, C.act e γ * δ, by simpa [mul_assoc] using this h⟩

theorem map_proj : map C.proj (𝓝 1) = 𝓝 1 := by
  rw [C.isOpenMap_proj.map_nhds_eq C.continuous_proj.continuousAt, map_one]

theorem map_eq_localGalois : map (fun e => (C.proj e).toRingEquiv) (𝓝 1) = localGalois p :=
  congrArg (map AlgEquiv.toRingEquiv) C.map_proj

variable [CompactSpace D]

theorem tendsToOne_act : TendsToOne (𝓝 1) C.act := by
  refine ⟨.of_forall C.continuous_act, fun N => ?_⟩
  simpa using isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : C.E)) (P := fun e x => x⁻¹ * C.act e x ∈ N)
    fun x _ => (continuous_snd.inv.mul C.continuous_act_prod).tendsto' (1, x) 1 (by simp) N.mem_nhds_one

variable [TotallyDisconnectedSpace D]

theorem tendsToOne_levelAut : TendsToOne (𝓝 1) (C.levelAut U) := C.tendsToOne_act.restrict U.isOpen

theorem eventually_coe_levelAut : ∀ᶠ e in 𝓝 1, ∀ x, (C.levelAut U e x : D) = C.act e x :=
  (C.tendsToOne_act.eventually_mem_iff U.isOpen).mono fun _ => coe_restrictAut

variable {C U} {e f : C.E}

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.PuncturedCurve
