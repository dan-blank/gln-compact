import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.ThicknessEdgeAgreement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.LiftChange

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem as_gal {F E J F' E' J' : Type} [Group F] [Group E] [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F']
    [Group E'] [TopologicalSpace E'] {C : Cv p F E J} {C' : Cv p F' E' J'} {ι' : F' →* E'} {ψ : C.M ≃+* C'.M}
    {T T1 : Fx C.π ≃+* Fx C'.π} {ε : ℕ → Qb p} {pr' : E' →* padicAbsGaloisGroup p} {y' : J' → F'} {h' : ℤ_[p]} {g' : ℕ}
    (hC' : C'.IsCurveGaloisGroup ε ι' pr' y' h' g') (h : C.OverT C' ψ T) (h1 : C.OverT C' ψ T1) :
    ∃ c : E', pr' c = 1 ∧ ∀ (e : E) (e1 e2 : E'), C.ConjugatesAction C' T1 e e1 → C.ConjugatesAction C' T e e2 → e1 = c * e2 * c⁻¹ := by
  have hM : ∀ z : C'.M, (T.symm.trans T1) (algebraMap C'.M (Fx C'.π) z) = algebraMap C'.M (Fx C'.π) z := fun z => by
    obtain ⟨z, rfl⟩ := ψ.surjective z
    rw [RingEquiv.trans_apply, ← h, RingEquiv.symm_apply_apply, h1, h]
  obtain ⟨c, hc⟩ := hC'.2.2.2.2.2.2.2.2.2.1 (T.symm.trans T1) fun z _ => hM z
  refine ⟨c, AlgEquiv.ext fun s => ?_, fun e e1 e2 a1 a2 => ?_⟩
  · apply (algebraMap (Qb p) C'.M).injective
    apply (algebraMap C'.M (Fx C'.π)).injective
    rw [← (hC'.2.2.2.2.1 c).1 s]
    exact (hC'.2.2.2.2.2.2.2.2.1 c _).symm.trans (by rw [hc]; exact hM _)
  · rw [eq_mul_inv_iff_mul_eq]
    refine hC'.2.2.2.2.2.1 (RingEquiv.ext fun z => ?_)
    obtain ⟨z, rfl⟩ := T.surjective z
    rw [map_mul, map_mul, RingAut.mul_apply, RingAut.mul_apply, ← a2, hc, RingEquiv.trans_apply,
      RingEquiv.trans_apply, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply, a1]

theorem as_cyc_iff {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F'] (φ : F ≃* F')
    (hφ : Continuous φ) {y : F} {y' : F'} (h : φ y = y') (z : F) : z ∈ Cyc y ↔ φ z ∈ Cyc y' := by
  subst h
  refine ⟨fun hz => grp_map_mem (φ : F →* F') hφ hz, fun hz => ?_⟩
  simpa using grp_map_mem (φ.symm : F' →* F) (as_symm_cont φ hφ) hz

variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n}
  {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
  [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] {π' : E' →* Γ} {g' k' : ℕ} {α' β' : Fin g' → π'.ker}
  {x' : Fin n → π'.ker} {G' : CuspidalGraphOfGroups π'.ker k' n}
  {ε : ℕ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ℤ_[p]ˣ} {C' : Cvs G'} {h' : Fin (G'.r + 1) → ℤ_[p]ˣ}

theorem as_flip {b1 b2 : GraphFlag k n} {t : π.ker} (h : Edge G b1 b2 t) : b2 = flip b1 := by
  obtain ⟨e, ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩⟩ := h <;> rfl

theorem as_edge_ex (I : CuspidalGraphOfGroups.Iso G G') (hL : Legs I) (e : Fin k) :
    ∃ t' : π'.ker, Edge G' (I.τ (Sum.inl (e, true))) (I.τ (Sum.inl (e, false))) t' := by
  have h1 : I.τ (Sum.inl (e, false)) = flip (I.τ (Sum.inl (e, true))) := I.hfl (Sum.inl (e, true))
  rw [h1]
  rcases h : I.τ (Sum.inl (e, true)) with ⟨e', _ | _⟩ | j
  · exact ⟨_, e', Or.inr ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨_, e', Or.inl ⟨rfl, rfl, rfl⟩⟩
  · exact absurd (I.τ.injective (h.trans (hL j).symm)) Sum.inl_ne_inr

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
