import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.PowerValueStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative WithZero Module Submodule
theorem finrank_quotient_eq_add_one {k L : Type} [Field k] [AddCommGroup L] [Module k L] {W W' : Submodule k L} {a : L} (h : a ∉ W) (e : W' = W ⊔ span k {a}) :
    (Module.Finite k W ↔ Module.Finite k W') ∧ (Module.Finite k W → finrank k W' = finrank k W + 1) ∧ (Module.Finite k (L ⧸ W) ↔ Module.Finite k (L ⧸ W')) ∧
    (Module.Finite k (L ⧸ W) → finrank k (L ⧸ W) = finrank k (L ⧸ W') + 1) := by
  subst e
  have q := quotientQuotientEquivQuotientSup W (span k {a})
  have m : (span k {a}).map W.mkQ = span k {W.mkQ a} := by simp [map_span]
  refine ⟨⟨fun _ => inferInstance, fun _ => Submodule.finiteDimensional_of_le (le_sup_left (b := span k {a}))⟩, fun _ => by
    have := finrank_sup_add_finrank_inf_eq W (span k {a})
    rwa [(disjoint_span_singleton_of_notMem h).eq_bot, finrank_bot, finrank_span_singleton fun e : a = 0 => h (e ▸ zero_mem _)] at this, ⟨fun _ => q.finiteDimensional, fun _ => ?_⟩, fun _ => ?_⟩
  · have := q.symm.finiteDimensional
    exact Module.Finite.of_submodule_quotient ((span k {a}).map W.mkQ)
  · rw [← q.finrank_eq, ← finrank_quotient_add_finrank ((span k {a}).map W.mkQ), m, finrank_span_singleton (by simpa using h)]
theorem subspaceExtensionStatement_holds : SubspaceExtensionStatement := by
  rintro k L _ _ _ U _ V a e h rfl
  by_cases c : a ∈ U ⊔ V
  · obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.1 c
    have e1 : U ⊔ span k {u + v} ⊔ V = U ⊔ V := le_antisymm (sup_le (sup_le le_sup_left ((span_singleton_le_iff_mem _ _).2 c)) le_sup_right) (sup_le_sup_right le_sup_left _)
    have e2 : U ⊔ span k {u + v} = span k {v} ⊔ U := le_antisymm (sup_le le_sup_right ((span_singleton_le_iff_mem _ _).2 (add_mem (mem_sup_right hu) (mem_sup_left (mem_span_singleton_self v)))))
      (sup_le ((span_singleton_le_iff_mem _ _).2 (by simpa using sub_mem (mem_sup_right (S := U) (mem_span_singleton_self (R := k) (u + v))) (mem_sup_left hu))) le_sup_left)
    obtain ⟨a1, a2, -⟩ := finrank_quotient_eq_add_one (W := U ⊓ V) (W' := (U ⊔ span k {u + v}) ⊓ V) (fun m => h (add_mem hu m.1)) (by rw [e2, sup_inf_assoc_of_le _ ((span_singleton_le_iff_mem _ _).2 hv), sup_comm])
    rw [IsIndexOfSubspacePair, IsIndexOfSubspacePair, e1, ← a1]
    exact and_congr_right fun f => and_congr_right fun _ => by rw [a2 f]; omega
  · have e1 : (U ⊔ span k {a}) ⊓ V = U ⊓ V := le_antisymm (fun x ⟨m, v⟩ => ⟨by
      obtain ⟨u, hu, _, ha, rfl⟩ := mem_sup.1 m
      obtain ⟨t, rfl⟩ := mem_span_singleton.1 ha
      by_cases t0 : t = 0
      · simpa [t0] using hu
      · exact (c ((smul_mem_iff _ t0).1 (by simpa using sub_mem (mem_sup_right (S := U) v) (mem_sup_left hu)))).elim, v⟩) (inf_le_inf_right _ le_sup_left)
    obtain ⟨-, -, a1, a2⟩ := finrank_quotient_eq_add_one c (sup_right_comm U _ V)
    rw [IsIndexOfSubspacePair, IsIndexOfSubspacePair, e1, ← a1]
    exact and_congr_right fun _ => and_congr_right fun f => by rw [a2 f]; omega
end ProPGrothendieck.MarkedExtensions₂
