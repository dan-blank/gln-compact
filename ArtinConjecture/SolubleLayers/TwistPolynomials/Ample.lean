import ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.InductiveStep
namespace ArtinSoluble.G
open R Charts
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' L'' : LimitField p} {ι ι' σ B : Type} [CommRing B]
  {χ χ' χ'' η : C.UnitValuedFunctions} {w : ι → Place p} {w' : ι' → Place p} {c : ι → ι} {π : ι' → ι} {v : Place p} {W Z F : Set (Place p)}
variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
namespace Ctx
private theorem P_of_mem (j : C.O →+* B) (h : ∀ a, w' a ∈ (w (π a)).prime L) : C.P L j χ w' = fun e => part π (C.P L j χ w e) := by
  ext e J; rw [← P_comp, P, A_congr_prime h]; rfl

theorem ample (C : Ctx D) (hL : IsLayer D L) : C.Ample L := by
  refine IsLayer.induction (P := C.Ample) (.inl rfl) hL hL.isFld.reached.le_K (fun ι _ _ w c hw _ => ?_) fun L L' l l' _ _ s am ι _ _ w c hw sp => ?_
  · obtain ⟨χ, n, -, h⟩ := C.base hw (f := Empty.elim) (c' := id) (fun a => a.elim) (fun a => a.elim) fun a => a.elim
    exact ⟨χ, n, fun H hH => (h H 0 hH ⟨by simp [IsSkew], by simp [diff]⟩).comp Sum.inl⟩
  obtain ⟨Δ, _, _, ⟨Q⟩⟩ := LayerInduction.exists_gal l l' s
  have := Classical.decEq Δ
  have le : L' ≤ L := s.galois.le
  have cs : IsCStablePrimeSet D L (primesOf L (Set.range w)) := ⟨isPrimeSet_primesOf _ ((Set.finite_range w).image _), fun x hx => by
    obtain ⟨i, hi⟩ := LayerInduction.mem_primes.1 hx
    have : D.c • w i ∈ (w (c i)).prime L := (hw.conj i).imp fun _ h => ⟨le h.1, h.2⟩
    exact LayerInduction.mem_primes.2 ⟨c i, LayerInduction.mem_iff.1 this ▸ LayerInduction.conj_prime s.lower hi⟩⟩
  obtain ⟨n, v, cv, hv, e⟩ := cs.exists_lines (by
    rintro _ ⟨_, ⟨i, rfl⟩, g, hg, rfl⟩
    exact ⟨(hw.line i).smul (D.setting_le_conjugationFixedField (s.lower.reached.le_K hg)), fun x hx => le (by
      simpa [mul_assoc] using s.galois.conj_mem g hg _ (hw.unram i (Place.mem_I_smul.1 hx)))⟩)
  obtain ⟨q, lq, hq⟩ := exists_new_split_probes_through l' (C.isChar_one s.upper.reached.le_K) ((Set.finite_range v).image _) (Fin (enough (Fintype.card Δ * rk D L)))
  obtain ⟨c', χ, l1, ni, fu⟩ := LayerInduction.ample_up Q am (hv.sum (lq L s.lower le) fun i => (hq i).1)
    (Sum.forall.2 ⟨fun k => by
      obtain ⟨i, g, hg, h⟩ := LayerInduction.mem_primes.1 (e.le (LayerInduction.self_primes k))
      rw [Sum.elim_inl, ← h]; exact Q.split_smul (sp i) hg, fun i => (hq i).2.1⟩)
    ((Fintype.card_fin _).ge.trans (Fintype.card_le_of_injective (fun i => ⟨.inr i, rfl⟩) fun _ _ h => Sum.inr_injective (congrArg Subtype.val h)))
  have : ∀ i, ∃ a, w i ∈ (Q.up (Sum.elim v fun i => (q i).w) a).prime L' := fun i => by
    obtain ⟨k, g, hg, h⟩ := LayerInduction.mem_primes.1 (e.ge (LayerInduction.self_primes i))
    rw [← h]; exact ⟨_, Q.mem_up (w := Sum.elim v fun i => (q i).w) ⟨g, hg⟩ (.inl k)⟩
  generalize Q.up (Sum.elim v fun i => (q i).w) = u at *
  choose f hf using this
  refine ⟨χ, ⟨⟨ni.twist, ni.reg, fun i => (hf i).elim fun g h => h.2 ▸ (ni.through _).smul s.upper.reached.le_K ni.reg.isChar' h.1⟩, ni.good, ni.anti⟩, ?_⟩
  rw [P_of_mem C.red hf]
  exact fu.part (l1.invol s.upper) (fun i j h => hw.distinct i j (by rw [LayerInduction.mem_iff.1 (hf i), h]; exact hf j))
    fun i => LayerInduction.idx_eq l1.distinct (LayerInduction.mem_iff.1 (hf (c i)) ▸ hw.conj i) (LayerInduction.conj_idx l1 s.upper (hf i))

end Ctx
end ArtinSoluble.G
