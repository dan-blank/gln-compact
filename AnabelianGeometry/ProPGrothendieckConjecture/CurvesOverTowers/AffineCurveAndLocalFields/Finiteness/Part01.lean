import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.PrincipalIdeals

namespace ProPGrothendieck.CurvesOverTowers
variable {D T : Type} [AddCommGroup D] [AddCommGroup T]
theorem f2_cnt (f : D →+ T) (A : AddSubgroup D) : Nat.card A = Nat.card (A ⊓ f.ker : AddSubgroup D) * Nat.card (A.map f) := by
  have h1 := AddSubgroup.card_mul_index (f.comp A.subtype).ker
  rw [AddSubgroup.index_ker, ← AddMonoidHom.map_range, AddSubgroup.range_subtype, ← AddMonoidHom.comap_ker] at h1
  rw [← h1]; congr 1
  rw [← AddSubgroup.card_map_of_injective A.subtype_injective, AddSubgroup.map_comap_eq, AddSubgroup.range_subtype]
def f2_t (n : ℕ) (D : Type) [AddCommGroup D] : AddSubgroup D := (nsmulAddMonoidHom n).ker
theorem f2_m {n : ℕ} {x : D} : x ∈ f2_t n D ↔ n • x = 0 := Iff.rfl
theorem f2_fin {q : ℕ} (h : {x : D | q • x = 0}.Finite) (k : ℕ) : Finite (f2_t (q ^ k) D) := by
  induction k with
  | zero => exact Set.Finite.subset (Set.finite_singleton 0) fun x hx => by simpa [f2_m] using hx
  | succ k ih =>
    have a : Finite (f2_t (q ^ (k + 1)) D ⊓ (nsmulAddMonoidHom q).ker : AddSubgroup D) := Set.Finite.subset h fun x hx => hx.2
    have b : Finite ((f2_t (q ^ (k + 1)) D).map (nsmulAddMonoidHom q)) := Set.Finite.subset (s := (f2_t (q ^ k) D : Set D)) ih <| by
      rintro _ ⟨x, hx, rfl⟩
      exact (mul_nsmul' x _ _).symm.trans (pow_succ q k ▸ hx)
    exact Nat.finite_of_card_ne_zero (by rw [f2_cnt (nsmulAddMonoidHom q)]; exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne')
theorem f2_mono {q a b : ℕ} (h : a ≤ b) {x : D} (hx : q ^ a • x = 0) : q ^ b • x = 0 := by
  rw [← Nat.sub_add_cancel h, pow_add, mul_smul, hx, smul_zero]
theorem f1_holds : F1 := by
  intro q P T _ _ s hq ⟨dv, fi⟩ hF x k hx
  obtain ⟨F, F', fx, co, fk⟩ := hF x
  let G : T →+ T := F' - .id T
  have fG : Finite G.ker := Set.Finite.subset fk fun t ht => sub_eq_zero.1 ht
  obtain ⟨a, m, nd, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := Nat.card G.ker * Nat.card G.ker) (mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne') q hq.ne_one
  obtain ⟨y, rfl⟩ : ∃ y, q ^ a • y = x := by
    clear hm fx hx
    induction a generalizing x with
    | zero => exact ⟨x, by simp⟩
    | succ a ih => obtain ⟨y, rfl⟩ := ih x; obtain ⟨z, rfl⟩ := dv y; exact ⟨z, by rw [pow_succ, mul_smul]⟩
  let S := (f2_t (q ^ a) P).map s
  have := f2_fin fi a
  have fS : Finite S := Set.Finite.image s this
  have sG z : G (s z) = s (F z - z) := by simp [G, co]
  have le : S.map G ≤ S := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, f2_m.2 (by rw [smul_sub, ← map_nsmul, f2_m.1 hz]; simp), (sG z).symm⟩
  have ix : (S.map G).relIndex S ∣ Nat.card G.ker := by
    have h1 := AddSubgroup.card_mul_index ((S.map G).addSubgroupOf S)
    rw [Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe le).toEquiv, f2_cnt G S, mul_comm] at h1
    have : Finite (S.map G) := Set.Finite.image G fS
    rw [AddSubgroup.relIndex, Nat.eq_of_mul_eq_mul_right Nat.card_pos h1]
    exact AddSubgroup.card_dvd_of_le inf_le_right
  have h0 : G (s y) ∈ S := ⟨_, f2_m.2 (by rw [smul_sub, ← map_nsmul, fx, sub_self]), (sG y).symm⟩
  obtain ⟨c, hc⟩ := ix
  obtain ⟨t, ht, e⟩ : Nat.card G.ker • G (s y) ∈ S.map G := by
    rw [hc, mul_comm, mul_smul]; exact AddSubgroup.nsmul_mem _ (AddSubgroup.nsmul_relIndex_mem _ h0) c
  have h2 : Nat.card G.ker • (Nat.card G.ker • s y - t) = 0 := congrArg Subtype.val
    (card_nsmul_eq_zero' (x := (⟨Nat.card G.ker • s y - t, by rw [AddMonoidHom.mem_ker, map_sub, map_nsmul, e, sub_self]⟩ : G.ker)))
  have h3 : m • s (q ^ a • y) ∈ S := by
    rw [map_nsmul, ← mul_smul, mul_comm, ← hm, mul_smul, sub_eq_zero.1 ((smul_sub _ _ _).symm.trans h2)]; exact S.nsmul_mem ht _
  have h4 : s (q ^ a • y) ∈ S := by
    obtain ⟨u, v, e⟩ := Nat.isCoprime_iff_coprime.2 ((hq.coprime_iff_not_dvd.2 nd).pow_left k)
    rw [← one_zsmul (s _), ← e, add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, hx, smul_zero, zero_add]; exact S.zsmul_mem h3 v
  obtain ⟨z, hz, e⟩ := h4
  exact ⟨z, a, hz, e⟩
end ProPGrothendieck.CurvesOverTowers
