import Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.Defs
import Functoriality.SmallRank.AutomorphicForms.SymplecticTransfer.WhittakerHeredity
import Functoriality.SmallRank.LFunctions.LocalRankinSelberg.MirabolicEmbeddings
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficient
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {m n : ℕ}
abbrev wq (m n : ℕ) : SymplecticIndex₂ (m + n) → ℤ := wtL (maximalParabolicCocharacter m n)
theorem wq_eq_ite_rho (a : SymplecticIndex₂ (m + n)) : wq m n a = if (ρ _ a : ℕ) < m then 1 else if m + n + n ≤ (ρ _ a : ℕ) then -1 else 0 := by
  rcases a with a | a <;> have := a.2 <;> simp only [wq, wtL, maximalParabolicCocharacter, ρ_l, ρ_r, Sum.elim_inl, Sum.elim_inr] <;>
    split_ifs <;> omega
theorem wtL_neg (lam : Fin n → ℤ) (a) : wtL (-lam) a = -wtL lam a := by cases a <;> simp [wtL]
def ωf (m n : ℕ) (a : SymplecticIndex₂ (m + n)) : SymplecticIndex₂ (m + n) := (ρ _).symm ⟨if (ρ _ a : ℕ) < m then ρ _ a + (m + n + n) else
  if m + n + n ≤ (ρ _ a : ℕ) then ρ _ a - (m + n + n) else ρ _ a, by have := (ρ _ a).2; split_ifs <;> omega⟩
theorem ρ_ωf (a) : (ρ _ (ωf m n a) : ℕ) = if (ρ _ a : ℕ) < m then ρ _ a + (m + n + n) else
  if m + n + n ≤ (ρ _ a : ℕ) then ρ _ a - (m + n + n) else ρ _ a := by simp [ωf]
theorem ρ_ext {a b : SymplecticIndex₂ n} (h : (ρ n a : ℕ) = ρ n b) : a = b := (ρ n).injective (Fin.ext h)
theorem ωf_inv : Function.Involutive (ωf m n) := fun a => ρ_ext (by
  have := (ρ _ a).2; simp only [ρ_ωf]; split_ifs <;> omega)
def ω (m n : ℕ) : Equiv.Perm (SymplecticIndex₂ (m + n)) := (ωf_inv (m := m) (n := n)).toPerm _
theorem ρ_ω (a) : (ρ _ (ω m n a) : ℕ) = if (ρ _ a : ℕ) < m then ρ _ a + (m + n + n) else
  if m + n + n ≤ (ρ _ a : ℕ) then ρ _ a - (m + n + n) else ρ _ a := ρ_ωf a
theorem ω_ω (a) : ω m n (ω m n a) = a := ωf_inv a
theorem ω_swap (a) : ω m n a.swap = (ω m n a).swap := ρ_ext (by
  have := (ρ _ a).2; simp only [ρ_ω, ρ_swap, Fin.val_rev]; split_ifs <;> omega)
theorem wq_omega_eq_neg (a) : wq m n (ω m n a) = -wq m n a := by
  have := (ρ _ a).2; simp only [wq_eq_ite_rho, ρ_ω]; split_ifs <;> omega
theorem ω_le {a b} (h : wq m n a = wq m n b) : ρ _ (ω m n a) ≤ ρ _ (ω m n b) ↔ ρ _ a ≤ ρ _ b := by
  have := (ρ _ a).2; have := (ρ _ b).2; simp only [wq_eq_ite_rho, ρ_ω, Fin.le_def] at *; split_ifs at * <;> omega
theorem ω_cons {a b} (h : wq m n a = wq m n b) : cons (ω m n a) (ω m n b) ↔ cons a b := by
  have := (ρ _ a).2; have := (ρ _ b).2; simp only [wq_eq_ite_rho, ρ_ω, cons] at *; split_ifs at * <;> omega
theorem wq_antitone_rho {a b} (h : ρ _ a ≤ ρ _ b) : wq m n b ≤ wq m n a := by
  simp only [wq_eq_ite_rho, Fin.le_def] at *; split_ifs at * <;> omega
theorem et_ρ (a : SymplecticIndex₂ n) : et v a = (-1) ^ (n + 1 + ρ n a) := by
  rcases a with a | a
  · simp [et, LocalHarmonicAnalysis.GelfandKazhdan.dd, sg, ρ_l]
  · have := a.2
    rw [ρ_r, show n + 1 + (n + n - (a + 1)) = n + a + 2 * (n - a - 1) + 2 by omega]
    simp [et, LocalHarmonicAnalysis.GelfandKazhdan.dd, sg, pow_add, pow_mul]
def IsMonomialWithLongPerm (r : Sp (m + n) (Fv F v)) : Prop := ∀ a, Sg r a (ω m n a)
variable {r u : Sp (m + n) (Fv F v)}
theorem IsMonomialWithLongPerm.inv (h : IsMonomialWithLongPerm r) : IsMonomialWithLongPerm r⁻¹ := fun a => by simpa [ω_ω] using (h (ω m n a)).inv
theorem IsMonomialWithLongPerm.N (h : IsMonomialWithLongPerm r) (hu : u ∈ MaximalParabolicRadical₂ v m n) : r * u * r⁻¹ ∈ localUnipotentRadicalSp v (-maximalParabolicCocharacter m n) := mem_uSp.2 fun a b e =>
  mon_one h (mem_uSp.1 hu _ _ (by rw [wtL_neg, wtL_neg] at e; have := wq_omega_eq_neg a; have := wq_omega_eq_neg b; simp only [wq] at *; omega))
theorem IsMonomialWithLongPerm.N' (h : IsMonomialWithLongPerm r) (hu : u ∈ localUnipotentRadicalSp v (-maximalParabolicCocharacter m n)) : r * u * r⁻¹ ∈ MaximalParabolicRadical₂ v m n := mem_uSp.2 fun a b e =>
  mon_one h (mem_uSp.1 hu _ _ (by rw [wtL_neg, wtL_neg]; have := wq_omega_eq_neg a; have := wq_omega_eq_neg b; simp only [wq] at *; omega))
theorem IsMonomialWithLongPerm.M (h : IsMonomialWithLongPerm r) (hu : u ∈ MaximalParabolicLevi v m n) : r * u * r⁻¹ ∈ MaximalParabolicLevi v m n := mem_leviSp.2 fun a b e =>
  (mon_ne h _ _ _).2 (mem_leviSp.1 hu _ _ (by have := wq_omega_eq_neg a; have := wq_omega_eq_neg b; simp only [wq] at *; omega))
theorem IsMonomialWithLongPerm.U (h : IsMonomialWithLongPerm r) (hu : u ∈ BorelUnipotentSp _ v) (hm : u ∈ MaximalParabolicLevi v m n) : r * u * r⁻¹ ∈ BorelUnipotentSp _ v := mem_borelUnipotentSp.2 fun a b e => by
  by_cases c : wq m n b = wq m n a
  · exact mon_one h (mem_borelUnipotentSp.1 hu _ _ ((ω_le c).2 e))
  · rw [mem_leviSp.1 (h.M hm) a b (Ne.symm c), one_apply_ne (by rintro rfl; simp at c)]
theorem ex_r : ∃ r : Sp (m + n) (Fv F v), IsMonomialWithLongPerm r ∧ (∀ a, ‖r.val a (ω m n a)‖ = 1) ∧
    ∀ u ∈ BorelUnipotentSp _ v, u ∈ MaximalParabolicLevi v m n → genericCharacterArg 2⁻¹ (r * u * r⁻¹) = genericCharacterArg 2⁻¹ u := by
  let c : ℤ → Fv F v := fun z => if z = -1 then (-1) ^ m else 1
  have cc : ∀ z, c z * c z = 1 := fun z => by simp only [c]; split_ifs <;> simp [← mul_pow]
  obtain ⟨r, hr⟩ := exists_mon (v := v) (ω m n) ω_swap (fun a => LocalHarmonicAnalysis.GelfandKazhdan.dd v _ a * LocalHarmonicAnalysis.GelfandKazhdan.dd v _ (ω m n a) * c (wq m n a))
    fun a => by
      have e : et v (ω m n a) * (c (wq m n a) * c (wq m n a.swap)) = et v a := by
        have := (ρ _ a).2
        rw [et_ρ, et_ρ, show wq m n a.swap = -wq m n a from doubledWeight_swap _ a, ρ_ω, wq_eq_ite_rho]
        split_ifs with h1 h2
        · simp [c, pow_add, mul_assoc, ← mul_pow]
        · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h2
          simp [c, hk, pow_add, ← mul_pow]; ring_nf; rw [pow_mul' _ n 3, show (-1 : Fv F v) ^ 3 = -1 by ring]
        · simp [c]
      have := diagonalSign_mul_self (v := v) a; have := diagonalSign_mul_self (v := v) a.swap
      rw [ω_swap]; unfold et at e; grind
  have h : IsMonomialWithLongPerm r := fun a => (hr a).1
  have sq : ∀ a, r.val a (ω m n a) * r.val a (ω m n a) = 1 := fun a => by
    have := diagonalSign_mul_self (v := v) a; have := diagonalSign_mul_self (v := v) (ω m n a); have := cc (wq m n a)
    rw [(hr a).2]; grind
  refine ⟨r, h, fun a => by rcases mul_self_eq_one_iff.1 (sq a) with e | e <;> simp [e], fun u hu hm => ?_⟩
  refine mul_left_cancel₀ two_ne_zero ?_
  rw [two_mul_genericArgument hu, two_mul_genericArgument (h.U hu hm), ← Equiv.sum_comp (ω m n) (fun a => ∑ b, if cons a b then _ * u.val a b else 0)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (ω m n) (fun b => if cons _ b then _ * u.val _ b else 0)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [monomial_conj_val h]
  by_cases e : wq m n a = wq m n b
  · simp only [ω_cons e]
    split_ifs
    · rw [inv_eq_of_mul_eq_one_left (sq b), (hr a).2, (hr b).2, e]
      have := diagonalSign_mul_self (v := v) a; have := diagonalSign_mul_self (v := v) b; have := cc (wq m n b)
      grind
    · rfl
  · simp [mem_leviSp.1 hm (ω m n a) (ω m n b) (by have := wq_omega_eq_neg a; have := wq_omega_eq_neg b; simp only [wq] at *; omega)]
variable (v m n) in
def rs : Sp (m + n) (Fv F v) := (ex_r (v := v)).choose
theorem Mo_rs : IsMonomialWithLongPerm (rs v m n) := ex_r.choose_spec.1
theorem argN_rs_conj : ∀ u ∈ BorelUnipotentSp _ v, u ∈ MaximalParabolicLevi v m n → genericCharacterArg 2⁻¹ (rs v m n * u * (rs v m n)⁻¹) = genericCharacterArg 2⁻¹ u := ex_r.choose_spec.2.2
theorem isClosed_NQ : IsClosed (MaximalParabolicRadical₂ v m n : Set (Sp (m + n) (Fv F v))) := uSp_closed _
instance : LocallyCompactSpace (MaximalParabolicRadical₂ v m n) := locallyCompactSpace_closed_subgroup isClosed_NQ
theorem explicit_unipotentHaarMeasure_holds : LocalCoefficients.UnipotentHaarMeasure := fun F _ _ v m n =>
  normalizedHaar_spec_of_isCompact_isOpen (B := {g : MaximalParabolicRadical₂ v m n | g.1 ∈ Kv _ v}) (isClosed_NQ.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_integralSp)
    (isOpen_Kv.preimage continuous_subtype_val) ⟨1, one_mem (Kv _ v)⟩
end LocalCoefficients.SymplecticLocalCoefficient
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficient
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {m n : ℕ}
variable {x u w l : Sp (m + n) (Fv F v)}
theorem rtE_one_entry_ne_zero {k : ℕ} {a b : SymplecticIndex₂ k} (h : a ≠ b) : (rtE h (1 : Fv F v)).val a b ≠ 0 := by
  rw [rootElement_val₂, one_apply_ne h, if_pos ⟨rfl, rfl⟩]
  split_ifs with e
  · rw [e.1, LocalHarmonicAnalysis.GelfandKazhdan.symplecticSign_swap₂]; have := symplecticSign_mul_self₂ (v := v) b
    simp only [neg_mul, this]; norm_num
  · simp
theorem entry_eq_zero_of_col_weight_one {k : ℕ} {lam : Fin k → ℤ} (hl : ∀ a, wtL lam a ≤ 1) {x : Sp k (Fv F v)}
    (h : ∀ u ∈ localUnipotentRadicalSp v lam, x⁻¹ * u * x ∈ localUnipotentRadicalSp v lam) {a b} (hb : wtL lam b = 1) (ha : wtL lam a ≠ 1) : x.val a b = 0 := by
  have ne : b ≠ a := by rintro rfl; exact ha hb
  have l := hl a
  have hu : rtE ne (1 : Fv F v) ∈ localUnipotentRadicalSp v lam := mem_uSp.2 fun i j e => by
    rw [rootElement_val₂, if_neg, if_neg, add_zero, add_zero]
    · rintro ⟨rfl, rfl⟩; simp only [doubledWeight_swap] at e; omega
    · rintro ⟨rfl, rfl⟩; omega
  have e := congrArg (fun g : Sp k (Fv F v) => g.val b b) (show rtE ne 1 * x = x * (x⁻¹ * rtE ne 1 * x) by group)
  have e' : (x * (x⁻¹ * rtE ne 1 * x)).val b b = x.val b b := by
    rw [mul_val, mul_apply, Finset.sum_congr rfl (g := fun c => x.val b c * (1 : Matrix _ _ (Fv F v)) c b)
      (fun c _ => by rw [mem_uSp.1 (h _ hu) c b (hb ▸ hl c)]), ← mul_apply, Matrix.mul_one]
  beta_reduce at e
  rw [e', mul_val, mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ b), ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨ne.symm, Finset.mem_univ a⟩),
    mem_uSp.1 hu b b le_rfl, one_apply_eq, one_mul, Finset.sum_eq_zero, add_zero, add_eq_left] at e
  · exact (mul_eq_zero.1 e).resolve_left (rtE_one_entry_ne_zero ne)
  · intro c hc
    simp only [Finset.mem_erase] at hc
    rw [rootElement_val₂, one_apply_ne hc.2.1.symm, if_neg (by simp [hc.1]), if_neg, add_zero, add_zero, zero_mul]
    rintro ⟨e1, rfl⟩; exact hc.1 (by rw [e1]; simp)
theorem entry_eq_zero_of_row_weight_neg_one {k : ℕ} {lam : Fin k → ℤ} (hl : ∀ a, wtL lam a ≤ 1) {x : Sp k (Fv F v)}
    (h : ∀ u ∈ localUnipotentRadicalSp v lam, x⁻¹ * u * x ∈ localUnipotentRadicalSp v lam) {a b} (ha : wtL lam a = -1) (hb : wtL lam b ≠ -1) : x.val a b = 0 := by
  have t : BlockTriangular x.val fun a => if wtL lam a = 1 then (0 : ℕ) else 1 := fun i j e => by
    refine entry_eq_zero_of_col_weight_one hl h ?_ ?_ <;> (dsimp only at e; split_ifs at e <;> simp_all)
  have i : x.val * (x⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel x)
  let _ := invertibleOfRightInverse _ _ i
  have t' := blockTriangular_inv_of_blockTriangular t
  rw [inv_eq_right_inv i] at t'
  have := t' (i := b.swap) (j := a.swap) (by simp only [doubledWeight_swap]; rw [if_pos (by omega), if_neg (by omega)]; simp)
  by_contra c
  exact inv_ne.2 (by simpa using c) this
theorem neg_one_le_wq_and_wq_le_one (a) : -1 ≤ wq m n a ∧ wq m n a ≤ 1 := by rw [wq_eq_ite_rho]; split_ifs <;> simp
theorem LongWeylElementProperties.lev (h : LongWeylElementProperties v m n w) : rs v m n * w ∈ MaximalParabolicLevi v m n := by
  have h1 : ∀ u ∈ localUnipotentRadicalSp v (maximalParabolicCocharacter m n), (rs v m n * w)⁻¹ * u * (rs v m n * w) ∈ localUnipotentRadicalSp v (maximalParabolicCocharacter m n) := fun u hu => by
    simpa [mul_assoc] using h.2.1 _ (Mo_rs.inv.N hu)
  have h2 : ∀ u ∈ localUnipotentRadicalSp v (-maximalParabolicCocharacter m n), (rs v m n * w)⁻¹ * u * (rs v m n * w) ∈ localUnipotentRadicalSp v (-maximalParabolicCocharacter m n) := fun u hu => by
    simpa [mul_assoc] using h.1 _ (Mo_rs.inv.N' hu)
  have l1 : ∀ a, wtL (maximalParabolicCocharacter m n) a ≤ 1 := fun a => (neg_one_le_wq_and_wq_le_one a).2
  have l2 : ∀ a, wtL (-maximalParabolicCocharacter m n) a ≤ 1 := fun a => by have := (neg_one_le_wq_and_wq_le_one a).1; rw [wtL_neg]; simp only [wq] at this; omega
  refine mem_leviSp.2 fun a b e => ?_
  have := neg_one_le_wq_and_wq_le_one a; have := neg_one_le_wq_and_wq_le_one b
  simp only [wq] at *
  by_cases c : wtL (maximalParabolicCocharacter m n) b = 1
  · exact entry_eq_zero_of_col_weight_one l1 h1 c (by omega)
  by_cases c : wtL (maximalParabolicCocharacter m n) b = -1
  · exact entry_eq_zero_of_col_weight_one l2 h2 (by rw [wtL_neg]; omega) (by rw [wtL_neg]; omega)
  by_cases c : wtL (maximalParabolicCocharacter m n) a = -1
  · exact entry_eq_zero_of_row_weight_neg_one l1 h1 c (by omega)
  · exact entry_eq_zero_of_row_weight_neg_one l2 h2 (by rw [wtL_neg]; omega) (by rw [wtL_neg]; omega)
theorem localUnipotentRadicalSp_lB_eq_NS {k : ℕ} : localUnipotentRadicalSp v (lB k) = BorelUnipotentSp k v := by rw [BorelUnipotentSp, ← weight_borelCocharacter]
theorem B_conj {k : ℕ} {p u : Sp k (Fv F v)} (hp : p ∈ parabolicSp v (lB k)) (hu : u ∈ BorelUnipotentSp k v) : p * u * p⁻¹ ∈ BorelUnipotentSp k v := by
  rw [← localUnipotentRadicalSp_lB_eq_NS] at *; exact u_conj hp hu
theorem rtE_mem_MQ {a b : SymplecticIndex₂ (m + n)} (h : a ≠ b) (e : wq m n a = wq m n b) (c : Fv F v) : rtE h c ∈ MaximalParabolicLevi v m n :=
  mem_leviSp.2 fun i j d => by
    rw [rootElement_val₂, if_neg, if_neg, add_zero, add_zero, one_apply_ne (by rintro rfl; simp at d)]
    · rintro ⟨rfl, rfl⟩; simp only [doubledWeight_swap, wq] at *; omega
    · rintro ⟨rfl, rfl⟩; exact d e
theorem borel (hx : x ∈ MaximalParabolicLevi v m n) (h : ∀ u ∈ BorelUnipotentSp _ v, u ∈ MaximalParabolicLevi v m n → x⁻¹ * u * x ∈ BorelUnipotentSp _ v) : x ∈ parabolicSp v (lB _) := by
  obtain ⟨s, hs, p, hp, q, hq, e⟩ := exists_bruhat_decomposition_leviSp _ (lB _) (lB _) ⟨x, hx⟩
  obtain ⟨π, ε, sp⟩ := SPerm.sp hs
  have e : x = p.1 * s.1 * q.1 := congrArg Subtype.val e
  have hp : p.1 ∈ parabolicSp v (lB _) := hp
  have hq : q.1 ∈ parabolicSp v (lB _) := hq
  have h' : ∀ u ∈ BorelUnipotentSp _ v, u ∈ MaximalParabolicLevi v m n → s.1⁻¹ * u * s.1 ∈ BorelUnipotentSp _ v := fun u hu hm => by
    have := B_conj hq (h _ (B_conj hp hu) (mul_mem (mul_mem p.2 hm) (inv_mem p.2)))
    simpa [e, mul_assoc] using this
  have bl : ∀ a, wq m n a = wq m n (π a) := fun a => by_contra fun c =>
    sp.ne a (by simpa [sp.2] using mem_leviSp.1 s.2 a (π a) c)
  have mo : StrictMono fun i => ρ _ (π ((ρ _).symm i)) := fun i j lt => by
    obtain ⟨a, rfl⟩ := (ρ _).surjective i
    obtain ⟨b, rfl⟩ := (ρ _).surjective j
    have ne : a ≠ b := by rintro rfl; simp at lt
    simp only [Equiv.symm_apply_apply]
    refine lt_of_le_of_ne ?_ (by simpa using ne)
    by_cases c : wq m n a = wq m n b
    · refine rank_le_of_mem_borelUnipotentSp (h' _ (rootElement_mem_unipotentRadicalSp ne (ρ_lt.1 lt) 1) (rtE_mem_MQ ne c 1)) fun z => rtE_one_entry_ne_zero (v := v) ne ?_
      have := sp.conj (s.1⁻¹ * rtE ne 1 * s.1) a b
      rw [z] at this; simpa [mul_assoc] using this
    · by_contra d
      have := wq_antitone_rho (not_le.1 d).le; have := wq_antitone_rho lt.le; have := bl a; have := bl b; omega
  have id : ∀ a, π a = a := fun a => by simpa using strict_id mo (ρ _ a)
  refine e ▸ mul_mem (mul_mem hp (mem_parabolicSp.2 fun a b d => ?_)) hq
  rw [sp.2, id, if_neg (by rintro rfl; simp at d)]
theorem LongWeylElementProperties.dec (h : LongWeylElementProperties v m n w) : ∃ z ∈ MaximalParabolicLevi v m n, (∀ l ∈ MaximalParabolicLevi v m n, z * l = l * z) ∧
    ∃ u ∈ BorelUnipotentSp _ v, u ∈ MaximalParabolicLevi v m n ∧ w = (rs v m n)⁻¹ * z * u := by
  have hx := LongWeylElementProperties.lev h
  set x := rs v m n * w with ex
  have k : ∀ u ∈ BorelUnipotentSp _ v, u ∈ MaximalParabolicLevi v m n → x⁻¹ * u * x ∈ BorelUnipotentSp _ v ∧ genericCharacterArg 2⁻¹ (x⁻¹ * u * x) = genericCharacterArg 2⁻¹ u := fun u hu hm => by
    have a := Mo_rs.inv.U hu hm
    have b := Mo_rs.inv.M hm
    have c := argN_rs_conj _ a b
    have := h.2.2 _ a b
    rw [← c] at this
    simpa [ex, mul_assoc] using this
  have hb := borel hx fun u a b => (k u a b).1
  have hz := leviProjection_mem_leviSp hb
  have hu := pj_inv_mul_mem_uSp hb
  rw [localUnipotentRadicalSp_lB_eq_NS] at hu
  set z := pj (lB _) x
  have dz : ∀ a b, a ≠ b → z.val a b = 0 := fun a b e => mem_leviSp.1 hz a b (by rw [weight_borelCocharacter]; exact borelWeight_injective.ne e)
  have sz : ∀ a, Sg z a ((Equiv.refl _) a) := fun a b e => dz a b e.symm
  have zM : z ∈ MaximalParabolicLevi v m n := mem_leviSp.2 fun a b e => dz a b (by rintro rfl; simp at e)
  have st : ∀ a b, cons a b → wq m n a = wq m n b → z.val a a = z.val b b := fun a b c e => by
    have lt := (cons_iff.1 c).1
    have ne : a ≠ b := by rintro rfl; simp at lt
    have i : ∀ a, z.val a.swap a.swap = (z.val a a)⁻¹ := fun a => by
      have := (sz a).one
      rw [symplectic_inv_apply, Equiv.refl_apply, WhittakerFunctionals.symplecticSign_mul_self₂, one_mul] at this
      exact eq_inv_of_mul_eq_one_right this
    have cj : z * rtE ne 1 * z⁻¹ = rtE ne (z.val a a * (z.val b b)⁻¹) := Subtype.ext (Matrix.ext fun s t => by
      have : z.val t t ≠ 0 := (sz t).ne
      rw [monomial_conj_val sz, Equiv.refl_apply, Equiv.refl_apply, rootElement_val₂, rootElement_val₂]
      simp only [mul_add, add_mul]
      congr 1
      · congr 1
        · by_cases d : s = t
          · subst d; simp [this]
          · simp [one_apply_ne d]
        · split_ifs with d
          · rw [d.1, d.2, mul_one]
          · simp
      · split_ifs with d
        · rw [d.1, d.2, i, i, inv_inv]; ring
        · simp)
    have r1 := rootElement_mem_unipotentRadicalSp ne (ρ_lt.1 lt) (1 : Fv F v)
    have := (k _ (B_conj (leviSp_le _ hz) r1) (mul_mem (mul_mem zM (rtE_mem_MQ ne e 1)) (inv_mem zM))).2
    rw [show x⁻¹ * (z * rtE ne 1 * z⁻¹) * x = (z⁻¹ * x)⁻¹ * rtE ne 1 * (z⁻¹ * x) by group,
      genericCharacterArg_mul _ (mul_mem (inv_mem hu) r1) hu, genericCharacterArg_mul _ (inv_mem hu) r1, genericCharacterArg_inv _ hu, cj, genericArgument_rootElement ne lt,
      genericArgument_rootElement ne lt, if_pos (show (ρ _ b : ℕ) = _ from c)] at this
    have := diagonalSign_mul_self (v := v) a; have := diagonalSign_mul_self (v := v) b; have : z.val b b ≠ 0 := (sz b).ne
    have : z.val a a * (z.val b b)⁻¹ = 1 := by grind
    exact (mul_inv_eq_one₀ ‹_›).1 this
  have ch : ∀ (j : ℕ) a b, (ρ _ b : ℕ) = ρ _ a + j → wq m n a = wq m n b → z.val a a = z.val b b := fun j => by
    induction j with
    | zero => intro a b e _; rw [ρ_ext e]
    | succ j ih =>
      intro a b e d
      let c := (ρ (m + n)).symm ⟨ρ _ a + 1, by have := (ρ (m + n) b).2; omega⟩
      have rc : (ρ _ c : ℕ) = ρ _ a + 1 := by simp [c]
      have := wq_antitone_rho (a := a) (b := c) (by rw [Fin.le_def]; omega)
      have := wq_antitone_rho (a := c) (b := b) (by rw [Fin.le_def]; omega)
      exact (st a c rc (by omega)).trans (ih c b (by omega) (by omega))
  refine ⟨z, zM, fun l hl => Subtype.ext (Matrix.ext fun a b => ?_), _, hu, mul_mem (inv_mem zM) hx, by simp [ex, mul_assoc]⟩
  rw [(sz a).row, mul_val, mul_apply, Finset.sum_eq_single b (fun c _ e => by rw [dz c b e, mul_zero]) (by simp),
    Equiv.refl_apply, mul_comm]
  by_cases e : wq m n a = wq m n b
  · rcases le_total (ρ _ a : ℕ) (ρ _ b) with d | d <;> obtain ⟨j, d⟩ := Nat.exists_eq_add_of_le d
    · rw [ch j a b d e]
    · rw [ch j b a d e.symm]
  · simp [mem_leviSp.1 hl a b e]
theorem LongWeylElementProperties.M (h : LongWeylElementProperties v m n w) : l ∈ MaximalParabolicLevi v m n ↔ w⁻¹ * l * w ∈ MaximalParabolicLevi v m n := by
  have hx := LongWeylElementProperties.lev h
  rw [show w⁻¹ * l * w = (rs v m n * w)⁻¹ * (rs v m n * l * (rs v m n)⁻¹) * (rs v m n * w) by group,
    Subgroup.mul_mem_cancel_right _ hx, Subgroup.mul_mem_cancel_left _ (inv_mem hx)]
  exact ⟨Mo_rs.M, fun a => by simpa [mul_assoc] using Mo_rs.inv.M a⟩
theorem LongWeylElementProperties.U (h : LongWeylElementProperties v m n w) (hm : l ∈ MaximalParabolicLevi v m n) (hu : w⁻¹ * l * w ∈ BorelUnipotentSp _ v) : l ∈ BorelUnipotentSp _ v := by
  have hm' := (LongWeylElementProperties.M h).1 hm
  obtain ⟨z, a, b, u, c, d, rfl⟩ := LongWeylElementProperties.dec h
  have k := mul_mem (mul_mem d hm') (inv_mem d)
  have := Mo_rs.inv.U (mul_mem (mul_mem c hu) (inv_mem c)) k
  have e := b _ k
  rw [← mul_inv_eq_iff_eq_mul] at e
  rw [← e] at this
  simpa [mul_assoc] using this
theorem LongWeylElementProperties.N (h : LongWeylElementProperties v m n w) (hu : u ∈ MaximalParabolicRadical₂ v m n) : w * u * w⁻¹ ∈ localUnipotentRadicalSp v (-maximalParabolicCocharacter m n) := by
  have := Mo_rs.inv.N (u_conj (leviSp_le _ (LongWeylElementProperties.lev h)) hu)
  simpa [mul_assoc] using this
end LocalCoefficients.SymplecticLocalCoefficient
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.InducedWhittakerFunctional
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 SymplecticTransfer.GeometricLemmaDoubleCoset AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.FourierJacobiUniqueness AutomorphicRepresentationsGL.Sp
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {m n : ℕ} {ψ : AddChar (Fv F v) Circle}
abbrev SymplecticParabolicBlock (v : Pl F) (m n : ℕ) := parabolicSp v (maximalParabolicCocharacter m n)
abbrev SymplecticGroupBlockSum (v : Pl F) (m n : ℕ) := Sp (m + n) (Fv F v)
structure LongWeylNormalisesLevi (w : SymplecticGroupBlockSum v m n) : Prop where
  p : LongWeylElementProperties v m n w
  mM : ∀ l, l ∈ MaximalParabolicLevi v m n ↔ w⁻¹ * l * w ∈ MaximalParabolicLevi v m n
  mU : ∀ u ∈ MaximalParabolicLevi v m n, w⁻¹ * u * w ∈ BorelUnipotentSp (m + n) v → u ∈ BorelUnipotentSp (m + n) v
theorem wt_mono (a b : SymplecticIndex₂ (m + n)) (h : wtB (m + n) a ≤ wtB (m + n) b) : wtL (maximalParabolicCocharacter m n) a ≤ wtL (maximalParabolicCocharacter m n) b := by
  rcases a with a | a <;> rcases b with b | b <;> have := a.2 <;> have := b.2 <;>
    simp only [wtB, wtL, maximalParabolicCocharacter, Sum.elim_inl, Sum.elim_inr] at h ⊢ <;> split_ifs <;> omega
theorem V_le : BorelUnipotentSp (m + n) v ≤ SymplecticParabolicBlock v m n := fun g h => mem_parabolicSp.2 fun a b e => by
  have : ¬ wtB (m + n) b ≤ wtB (m + n) a := fun c => (wt_mono b a c).not_gt e
  rw [mem_unipotentRadicalSp.1 h a b (by omega), one_apply_ne (by rintro rfl; omega)]
theorem opp {k} {lam : Fin k → ℤ} {g : Sp k (Fv F v)} (h : g ∈ localUnipotentRadicalSp v (-lam)) (h' : g ∈ parabolicSp v lam) : g = 1 :=
  Subtype.ext (Matrix.ext fun a b => by
    by_cases e : wtL lam a < wtL lam b
    · rw [mem_parabolicSp.1 h' a b e]; exact (one_apply_ne (by rintro rfl; omega)).symm
    · exact mem_uSp.1 h a b (by rw [doubledWeight_neg, doubledWeight_neg]; omega))
theorem pj_lamQ_mem_NS {u} (h : u ∈ BorelUnipotentSp (m + n) v) : pj (maximalParabolicCocharacter m n) u ∈ BorelUnipotentSp (m + n) v := by
  have := pj_mem_uSp_of_mem_uSp (lam' := lB (m + n)) (V_le h) (by rwa [localUnipotentRadicalSp, weight_borelCocharacter])
  rwa [localUnipotentRadicalSp, weight_borelCocharacter] at this
def ee (ψ : AddChar (Fv F v) Circle) {k} (g : Sp k (Fv F v)) : ℂ := ψ (genericCharacterArg 2⁻¹ g)
theorem isLocallyConstant_ee₂ (hc : Continuous ψ) {k} : IsLocallyConstant (ee ψ : Sp k (Fv F v) → ℂ) :=
  (char_lc hc).comp_continuous (continuous_genericCharacterArg 2⁻¹)
instance dN_haar : (dN v m n).IsHaarMeasure :=
  (normalizedHaar_spec_of_isCompact_isOpen (H := MaximalParabolicRadical₂ v m n) ((unipotentRadicalSp_closed (wtL (maximalParabolicCocharacter m n))).isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_integralSp)
    (isOpen_Kv.preimage continuous_subtype_val) ⟨1, one_mem (Kv (m + n) v)⟩).1
def cN {u} (h : u ∈ BorelUnipotentSp (m + n) v) : MaximalParabolicRadical₂ v m n ≃ₜ* MaximalParabolicRadical₂ v m n :=
  cA _ u (fun x hx => by simpa using u_conj (inv_mem (V_le h)) hx) fun x hx => u_conj (V_le h) hx
def SupportedInBigCell (f : SymplecticGroupBlockSum v m n → ℂ) : Prop := ∃ C : Set (MaximalParabolicRadical₂ v m n), IsCompact C ∧ ∀ g, f g ≠ 0 →
  ∃ p ∈ SymplecticParabolicBlock v m n, ∃ u ∈ C, g = p * (w0 v m n)⁻¹ * u.1
theorem cell_inj {w : SymplecticGroupBlockSum v m n} (h : LongWeylNormalisesLevi w) {p} (hp : p ∈ SymplecticParabolicBlock v m n) {y c : MaximalParabolicRadical₂ v m n}
    (e : w⁻¹ * y.1 = p * w⁻¹ * c.1) : y = c := by
  have : w⁻¹ * (y * c⁻¹).1 * w = p := by
    rw [Subgroup.coe_mul, ← mul_assoc, e]; simp
  have k := opp (h.p.1 _ (y * c⁻¹).2) (this ▸ hp)
  refine mul_inv_eq_one.1 (Subtype.ext ?_)
  rw [show (y * c⁻¹).1 = w * (w⁻¹ * (y * c⁻¹).1 * w) * w⁻¹ by group, k]; simp
theorem SupportedInBigCell.int (hc : Continuous ψ) (h : LongWeylNormalisesLevi (w0 v m n)) {f : SymplecticGroupBlockSum v m n → ℂ} (s : FSmooth f) (c : SupportedInBigCell f) :
    Integrable (fun u : MaximalParabolicRadical₂ v m n => f ((w0 v m n)⁻¹ * u.1) * ee ψ u.1) (dN v m n) := by
  obtain ⟨C, a, b⟩ := c
  refine Continuous.integrable_of_hasCompactSupport ((s.isLocallyConstant.continuous.comp (by fun_prop)).mul
    ((isLocallyConstant_ee₂ hc).continuous.comp continuous_subtype_val)) (HasCompactSupport.intro a fun y hy => ?_)
  by_contra z
  obtain ⟨p, hp, u, hu, e⟩ := b _ (left_ne_zero_of_mul z)
  exact hy (cell_inj h hp e ▸ hu)
theorem SupportedInBigCell.rt (h : LongWeylNormalisesLevi (w0 v m n)) {f : SymplecticGroupBlockSum v m n → ℂ} (c : SupportedInBigCell f) {u} (hu : u ∈ BorelUnipotentSp (m + n) v) : SupportedInBigCell (rt u f) := by
  obtain ⟨C, a, b⟩ := c
  have hu' := inv_mem hu
  refine ⟨(fun y => ⟨_, pj_inv_mul_mem_uSp (V_le hu')⟩ * cN hu' y) '' C, a.image (by fun_prop), fun g hg => ?_⟩
  obtain ⟨p, hp, y, hy, e⟩ := b _ hg
  refine ⟨p * ((w0 v m n)⁻¹ * pj (maximalParabolicCocharacter m n) u⁻¹ * w0 v m n), mul_mem hp (leviSp_le _ ((h.mM _).1 (leviProjection_mem_leviSp (V_le hu')))),
    _, ⟨y, hy, rfl⟩, ?_⟩
  rw [eq_mul_inv_of_mul_eq e]
  show _ = _ * ((pj (maximalParabolicCocharacter m n) u⁻¹)⁻¹ * u⁻¹ * (u⁻¹⁻¹ * y.1 * u⁻¹))
  group
end LocalCoefficients.InducedWhittakerFunctional
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.InducedWhittakerFunctional
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 SymplecticTransfer.GeometricLemmaDoubleCoset AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.FourierJacobiUniqueness AutomorphicRepresentationsGL.Sp
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {m n : ℕ} {ψ : AddChar (Fv F v) Circle}
open AutomorphicComparison (Rp GLv)
attribute [local irreducible] AutomorphicRepresentationsGL.Sp.w0
def e1 (m n : ℕ) : Fin m → SymplecticIndex₂ (m + n) := fun i => .inl (i.castAdd n)
def e0 (m n : ℕ) : SymplecticIndex₂ n → SymplecticIndex₂ (m + n) := Sum.map (Fin.natAdd m) (Fin.natAdd m)
theorem w1 (i) : wtL (maximalParabolicCocharacter m n) (e1 m n i) = 1 := by simp [e1, wtL, maximalParabolicCocharacter]
theorem w0' (i) : wtL (maximalParabolicCocharacter m n) (e0 m n i) = 0 := by cases i <;> simp [e0, wtL, maximalParabolicCocharacter]
theorem wm (i : Fin m) : wtL (maximalParabolicCocharacter m n) (.inr (i.castAdd n)) = -1 := by simp [wtL, maximalParabolicCocharacter]
theorem lev_lamQ_one_e1 : G4.Lev (maximalParabolicCocharacter m n) 1 (e1 m n) := ⟨fun a b e => by simpa [e1] using e, fun a => ⟨fun h => by
  rcases a with a | a <;> simp only [wtL, maximalParabolicCocharacter, Sum.elim_inl, Sum.elim_inr] at h <;> split_ifs at h with c <;>
    first | omega | exact ⟨⟨a, c⟩, rfl⟩, by rintro ⟨i, rfl⟩; exact w1 i⟩⟩
theorem lev_lamQ_zero_e0 : G4.Lev (maximalParabolicCocharacter m n) 0 (e0 m n) := ⟨Sum.map_injective.2 ⟨Fin.natAdd_injective _ _, Fin.natAdd_injective _ _⟩,
  fun a => ⟨fun h => by
    rcases a with a | a <;> induction a using Fin.addCases with
    | left a => simp [wtL, maximalParabolicCocharacter] at h
    | right a => first | exact ⟨.inl a, rfl⟩ | exact ⟨.inr a, rfl⟩, by rintro ⟨i, rfl⟩; exact w0' i⟩⟩
def aH : SymplecticParabolicBlock v m n →* GLv (Fin m) v := MonoidHom.mk' (fun p => ⟨p.1.val.submatrix (e1 m n) (e1 m n),
  (p.1⁻¹).val.submatrix (e1 m n) (e1 m n), lev_lamQ_one_e1.inv p.2, by simpa using lev_lamQ_one_e1.inv (inv_mem p.2)⟩)
  fun p q => Units.ext (lev_lamQ_one_e1.mul p.2 q.2)
def hH : SymplecticParabolicBlock v m n →* Sp n (Fv F v) where
  toFun p := ⟨p.1.val.submatrix (e0 m n) (e0 m n), SymplecticGroup.mem_iff.2 (by
    have h := lev_lamQ_zero_e0.inv p.2
    rw [show (p.1⁻¹).val.submatrix (e0 m n) (e0 m n) =
        -(J _ _ * (p.1.val.submatrix (e0 m n) (e0 m n))ᵀ * J _ _) from Matrix.ext fun a b => by
      rw [submatrix_apply, symplectic_inv_apply]
      rcases a with a | a <;> rcases b with b | b <;> simp [e0, Matrix.J, Matrix.mul_apply, sg, Matrix.one_apply]] at h
    simpa [Matrix.mul_assoc, J_squared] using congrArg (· * J (Fin n) (Fv F v)) h)⟩
  map_one' := Subtype.ext (submatrix_one _ lev_lamQ_zero_e0.1)
  map_mul' p q := Subtype.ext (lev_lamQ_zero_e0.mul p.2 q.2)
def pr : SymplecticParabolicBlock v m n →* GLv (Fin m) v × Sp n (Fv F v) := aH.prod hH
theorem lev_iff {a h} {l : SymplecticParabolicBlock v m n} : AutomorphicRepresentationsGL.Sp.Lev a h l.1 ↔ l.1 ∈ MaximalParabolicLevi v m n ∧ pr l = (a, h) :=
  and_congr_right' ⟨fun k => Prod.ext (Units.ext (Matrix.ext k.1)) (Subtype.ext (Matrix.ext k.2)), fun k => by
    cases k; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
theorem arg_lev {l : SymplecticParabolicBlock v m n} (h : l.1 ∈ MaximalParabolicLevi v m n) : genericCharacterArg 2⁻¹ l.1 = supA (pr l).1.val + genericCharacterArg 2⁻¹ (pr l).2 := by
  have z := mem_leviSp.1 h
  have a : ∀ i j, l.1.val (.inl (Fin.castAdd n i)) (.inl (Fin.natAdd m j)) = 0 := fun i j =>
    z (e1 m n i) (e0 m n (.inl j)) (by rw [w1, w0']; omega)
  have b : ∀ i j, l.1.val (.inl (Fin.natAdd m j)) (.inl (Fin.castAdd n i)) = 0 := fun i j =>
    z (e0 m n (.inl j)) (e1 m n i) (by rw [w1, w0']; omega)
  have c : ∀ i j, l.1.val (.inl (Fin.castAdd n i)) (.inr (Fin.natAdd m j)) = 0 := fun i j =>
    z (e1 m n i) (e0 m n (.inr j)) (by rw [w1, w0']; omega)
  have d : ∀ i j, l.1.val (.inl (Fin.castAdd n i)) (.inr (Fin.castAdd n j)) = 0 := fun i j =>
    z (e1 m n i) _ (by rw [w1, wm]; omega)
  have e : ∀ i j, l.1.val (.inl (Fin.natAdd m i)) (.inr (Fin.castAdd n j)) = 0 := fun i j =>
    z (e0 m n (.inl i)) _ (by rw [w0', wm]; omega)
  rw [GelfandKazhdan.genericArgument_eq_sum, GelfandKazhdan.genericArgument_eq_sum, superdiagonalSum_fin, ← add_assoc]
  simp only [Fin.sum_univ_add, a, b, c, d, e, ite_self, Finset.sum_const_zero, add_zero, zero_add, Fin.val_castAdd,
    Fin.val_natAdd, add_assoc m, add_right_inj]
  rfl
theorem pr_unipotent_of_mem_NS {l : SymplecticParabolicBlock v m n} (h : l.1 ∈ BorelUnipotentSp (m + n) v) : UniT (pr l).1 ∧ (pr l).2 ∈ BorelUnipotentSp n v := by
  have k := mem_unipotentRadicalSp.1 h
  refine ⟨fun i j e => (k (e1 m n i) (e1 m n j) ?_).trans (by simp [one_apply, lev_lamQ_one_e1.1.eq_iff]),
    mem_unipotentRadicalSp.2 fun i j e => (k (e0 m n i) (e0 m n j) ?_).trans (by simp [one_apply, lev_lamQ_zero_e0.1.eq_iff])⟩
  · simp only [e1, wtB, Sum.elim_inl, Fin.val_castAdd]; omega
  · rcases i with i | i <;> rcases j with j | j <;>
      simp only [e0, wtB, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, Fin.val_natAdd] at e ⊢ <;>
      have := i.2 <;> have := j.2 <;> push_cast <;> omega
structure NormalisesLeviFixesChar (w : SymplecticGroupBlockSum v m n) : Prop where
  mM : ∀ l, l ∈ MaximalParabolicLevi v m n ↔ w⁻¹ * l * w ∈ MaximalParabolicLevi v m n
  mU : ∀ u ∈ MaximalParabolicLevi v m n, u ∈ BorelUnipotentSp (m + n) v ↔ w⁻¹ * u * w ∈ BorelUnipotentSp (m + n) v
  arg : ∀ u ∈ MaximalParabolicLevi v m n, u ∈ BorelUnipotentSp (m + n) v → genericCharacterArg 2⁻¹ (w⁻¹ * u * w) = genericCharacterArg 2⁻¹ u
theorem NormalisesLeviFixesChar.one : NormalisesLeviFixesChar (1 : SymplecticGroupBlockSum v m n) := ⟨by simp, by simp, by simp⟩
theorem NormalisesLeviFixesChar.mul {w w' : SymplecticGroupBlockSum v m n} (h : NormalisesLeviFixesChar w) (h' : NormalisesLeviFixesChar w') : NormalisesLeviFixesChar (w * w') := by
  have e : ∀ l, (w * w')⁻¹ * l * (w * w') = w'⁻¹ * (w⁻¹ * l * w) * w' := fun l => by group
  refine ⟨fun l => by rw [e, ← h'.mM, ← h.mM], fun l a => by rw [e, ← h'.mU _ ((h.mM l).1 a), ← h.mU l a], fun l a b => ?_⟩
  rw [e, h'.arg _ ((h.mM l).1 a) ((h.mU l a).1 b), h.arg l a b]
end LocalCoefficients.InducedWhittakerFunctional
end
end
