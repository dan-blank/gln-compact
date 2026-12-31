import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part20

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.B
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield OrdinarySubgroupMapCondition)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup Kx)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem abv_sub_one_le_of_abv_pow_pow_sub_one_le {F : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) {y : F} {k : ℕ} {ρ : ℝ} (r0 : 0 ≤ ρ) (r1 : ρ ^ p ^ k ≤ 1) (vp : v p ≤ ρ ^ p ^ k) (h : v (y ^ p ^ k - 1) ≤ ρ ^ p ^ k) : v (y - 1) ≤ ρ := by
  have n0 := pow_ne_zero k hp.out.ne_zero
  let O : Subring F := { carrier := {a | v a ≤ 1}, mul_mem' := fun a b => (map_mul v _ _).trans_le (mul_le_one₀ a (v.nonneg _) b), one_mem' := v.map_one.le
                         add_mem' := fun a b => (na _ _).trans (max_le a b), zero_mem' := v.map_zero.trans_le zero_le_one, neg_mem' := fun a => (v.map_neg _).trans_le a }
  have m : y ∈ O := (pow_le_one_iff_of_nonneg (v.nonneg y) n0).1 ((map_pow v _ _).symm.trans_le (show y ^ p ^ k ∈ O by simpa using add_mem (show _ ∈ O from h.trans r1) O.one_mem))
  obtain ⟨r, e⟩ := exists_add_pow_prime_pow_eq hp.out (⟨y, m⟩ - 1 : O) 1 k
  have e' : (y - 1) ^ p ^ k = (y ^ p ^ k - 1) + -(p * ((⟨y, m⟩ - 1) * r : O)) := by
    have := congrArg Subtype.val e
    push_cast at this ⊢
    linear_combination (exp := 1) (by rw [sub_add_cancel] : (y - 1 + 1) ^ p ^ k = y ^ p ^ k) - this - one_pow (M := F) (p ^ k)
  refine le_of_pow_le_pow_left₀ n0 r0 ?_
  rw [← map_pow, e']
  exact (na _ _).trans (max_le h (by rw [v.map_neg, map_mul]; exact (mul_le_of_le_one_right (v.nonneg _) ((⟨y, m⟩ - 1) * r : O).2).trans vp))
variable {Y : Su p}
theorem mem_Lk_iff {U : Subgroup Y.Q} (τ : U →* Multiplicative ℤ_[p]) (k : ℕ) (d : Y.Q) : d ∈ CharacterLevelSubgroup₂ τ k ↔ ∃ h : d ∈ U, (p : ℤ_[p]) ^ k ∣ (τ ⟨d, h⟩).toAdd :=
  ⟨by rintro ⟨y, m, rfl⟩; exact ⟨y.2, Ideal.mem_span_singleton.1 m⟩, fun ⟨h, m⟩ => ⟨⟨d, h⟩, Ideal.mem_span_singleton.2 m, rfl⟩⟩
theorem isOpen_Lk {U : OpenSubgroup Y.Q} {τ : U.toSubgroup →* Multiplicative ℤ_[p]} (c : Continuous τ) (k : ℕ) : IsOpen (CharacterLevelSubgroup₂ τ k : Set Y.Q) := U.isOpen.isOpenMap_subtype_val _ (by
  rw [← PadicInt.ker_toZModPow]
  exact ((MeasureValuedCocycles.isLocallyConstant_toZModPow₉ k).comp_continuous (continuous_toAdd.comp c)).isOpen_fiber 0)
theorem conj_mem_characterLevelSubgroup {U : Subgroup Y.Q} (τ : U →* Multiplicative ℤ_[p]) (k : ℕ) {d u : Y.Q} (hu : u ∈ U) (m : d ∈ CharacterLevelSubgroup₂ τ k) : u⁻¹ * d * u ∈ CharacterLevelSubgroup₂ τ k := by
  obtain ⟨h, m⟩ := (mem_Lk_iff τ k d).1 m
  refine (mem_Lk_iff τ k _).2 ⟨mul_mem (mul_mem (inv_mem hu) h) hu, ?_⟩
  rwa [show τ ⟨u⁻¹ * d * u, _⟩ = τ ((⟨u, hu⟩ : U)⁻¹ * ⟨d, h⟩ * ⟨u, hu⟩) from rfl, τ.map_mul, τ.map_mul, τ.map_inv, inv_mul_cancel_comm]
theorem exists_continuous_monoidHom_of_additiveOn {G : Type} [Group G] [TopologicalSpace G] {H : Subgroup G} {E : G → ℤ_[p]} (h : ContinuousOn E H ∧ ∀ a ∈ H, ∀ b ∈ H, E (a * b) = E a + E b) : ∃ e : H →* Multiplicative ℤ_[p], Continuous e ∧ ∀ d, (e d).toAdd = E d :=
  ⟨MonoidHom.mk' (fun d => ofAdd (E d)) fun a b => congrArg ofAdd (h.2 _ a.2 _ b.2), continuous_ofAdd.comp h.1.domRestrict, fun _ => rfl⟩
theorem additiveOn_of_continuous_monoidHom {G : Type} [Group G] [TopologicalSpace G] {H : Subgroup G} {E : G → ℤ_[p]} {e : H →* Multiplicative ℤ_[p]} (c : Continuous e) (h : ∀ d, (e d).toAdd = E d) : ContinuousOn E H ∧ ∀ a ∈ H, ∀ b ∈ H, E (a * b) = E a + E b :=
  ⟨continuousOn_iff_continuous_domRestrict.2 ((continuous_toAdd.comp c).congr h), fun a m b o => by rw [← h ⟨a, m⟩, ← h ⟨b, o⟩, ← toAdd_mul, ← map_mul]; exact (h ⟨_, mul_mem m o⟩).symm⟩
theorem conj_action_pow_apply {Z : L.Su p} (t : Z.Q) (a : ℕ) (E : Z.Q → ℤ_[p]) (d : Z.Q) : (L.cj t ^ a) E d = E ((t ^ a)⁻¹ * d * t ^ a) := by
  induction a generalizing E with
  | zero => simp
  | succ a i => rw [pow_succ, Module.End.mul_apply, i, pow_succ, mul_inv_rev]; exact congrArg E (by simp only [mul_assoc])
variable {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {ζ : ℕ → Qb p} (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖)
end ProPGrothendieck.CurveTowers.T.B
