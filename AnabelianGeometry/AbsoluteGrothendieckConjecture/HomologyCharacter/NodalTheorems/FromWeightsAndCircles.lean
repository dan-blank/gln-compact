import AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.NodalTheorems.WithoutSecondHomologyCondition
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.SecondHomologyWeight.CircleWithSection

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.NodalTheorems
variable {p : ℕ} [Fact p.Prime]

theorem ex_circ (hI : InertiaChiOnH2Iff p) : CircleGivesWeightCondition p := fun hp Γ E _ _ _ _ _ _ π g a b hH hC =>
  have h := SecondHomologyWeight.weight_one_form_of_circle p hp Γ E π g a b hH hC
  ⟨h, (hI hp Γ E π g a b hH).2.1 h⟩
theorem ex_tree (hI : InertiaChiOnH2Iff p) : TreeFromWeightsAndNode p := fun hp Γ E _ _ _ _ _ _ π g a b hH h1 hN =>
  NodalSurfaceGroup.treeWithCharacterAction_holds p hp Γ E π g a b ((hI hp Γ E π g a b hH).2.1 h1) hN
theorem circleGivesChiOnOpenNormal_of_circle_weight (hC : CircleGivesWeightCondition p) : CircleGivesChiOnOpenNormal p := fun hp Γ E _ _ _ _ _ _ π g a b hH h =>
  NodalSurfaceGroup.circleSectionCyclotomicAction_holds p hp Γ E π g a b (hC hp Γ E π g a b hH h).2 h
theorem equivalenceWithoutWeights_of_local_theorem (hI : InertiaChiOnH2Iff p) (hT : CompleteCurveLocalTheoremFromWeights p) : EquivalenceWithoutWeights p := by
  intro hp Γ E _ _ _ _ _ _ π g hΓ hπ hs hg
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
  refine ⟨fun ⟨α, β, hP, ⟨V, ψ, W, hV, hW, h0, h1, h2⟩, hc⟩ => ?_, fun h => ?_⟩
  · refine ProfiniteSurfaceLocalTheorem.coreStatement_holds₃ p hp Γ E π g α β hΓ hπ hs hg hP fun N hN => ?_
    obtain ⟨U, u1, u2, EU, Γ1, E1, _, _, _, _, _, _, π1, Q, q, hQ, h⟩ := hc (N ⊓ V) (hN.inter hV)
    obtain ⟨-, -, q3, q4, q5, -, -, -, -, q10⟩ := id hQ
    have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p q4
    obtain ⟨a, b, hM⟩ := ProfiniteSurfaceLocalTheorem.maximal_proP_quotient_surface_group_holds p π.ker g α β U π1.ker q hg hP u2.1 q10
    exact ⟨U, u1.trans inf_le_left, u2, EU, Γ1, E1, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
      π1, Q, q, hQ, (hT hp Γ1 E1 π1 _ a b q3 q4 q5 ((ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds p π.ker U u2.1).2 _ q q10).1 hM).1
        ⟨h.1, ex_down hπ u2 hQ (u1.trans inf_le_right) hW h0 h1 h2, h.2⟩⟩
  · obtain ⟨α, β, hP, h2, hc⟩ := (LocalTheoremFromWeights₂.localTheoremClosedSurfaceGroup_holds₃ p hp Γ E π g hΓ hπ hs hg).2 h
    refine ⟨α, β, hP, ?_, hc⟩
    obtain ⟨U, -, u2, EU, Γ1, E1, _, _, _, _, _, _, π1, Q, q, hQ, k⟩ := hc ⊤ isOpen_univ
    obtain ⟨-, -, q3, q4, q5, -, -, -, -, q10⟩ := id hQ
    have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p q4
    obtain ⟨a, b, hM⟩ := ProfiniteSurfaceLocalTheorem.maximal_proP_quotient_surface_group_holds p π.ker g α β U π1.ker q hg hP u2.1 q10
    have k2 := (ProfiniteSurfaceLocalTheorem.secondHomologyConditionTransfer_holds p Γ E π g α β U EU Γ1 E1 π1 Q q _ a b hπ hg hP u2.1 hQ hM).1 h2
    exact ex_up hπ u2.1 hQ ((hI hp Γ1 E1 π1 _ a b
      ⟨q3, q4, q5, ((ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds p π.ker U u2.1).2 _ q q10).1, hM, k.1⟩).1.2 ⟨⊤, isOpen_univ, fun e _ _ => k2 e⟩)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.NodalTheorems
