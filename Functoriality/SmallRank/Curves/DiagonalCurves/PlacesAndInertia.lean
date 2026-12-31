import Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.ArtinReciprocity
import Functoriality.SmallRank.ClassFieldTheory.LocallyAlgebraic.CharacterPeriods
import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Functoriality.SmallRank.ClassFieldTheory.ArtinMap.TraceNormFormulas
import Functoriality.SmallRank.Curves.DiagonalCurves.CharacterCounting
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F
open scoped Classical Matrix Pointwise Topology
noncomputable section
namespace EllipticTateModule.InertiaCyclotomicReciprocity
variable {l : ℕ} [Fact l.Prime]
lemma numberField_intermediateField (k : Fld) (h : FiniteDimensional ℚ k) : NumberField k := { to_finiteDimensional := h }
lemma toZModPow_ez_eq_ep (n : ℕ) (g : G) :
    PadicInt.toZModPow n (ez l g : ℤ_[l]) = ((ClassFieldsTheory.R.ep (l ^ n) g : (ZMod (l ^ n))ˣ) : ZMod (l ^ n)) := by
  have h1 : (ClassFieldsTheory.R.ze (l ^ n)) ^ l ^ n = 1 := (ClassFieldsTheory.R.isPrimitiveRoot_chosenRootOfUnity (l ^ n)).pow_eq_one
  have e1 := ClassFieldsTheory.R.modCyclotomicChar_eq_of_apply_eq_pow (m := l ^ n) (g := g) (padicCyclotomicCharacter_spec (l := l) g h1)
  rw [e1, ZMod.natCast_zmod_val]; rfl
lemma exists_mem_Ine_ep_eq (n : ℕ) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) (t : (ZMod (l ^ n))ˣ) :
    ∃ g ∈ Ine P, ClassFieldsTheory.R.ep (l ^ n) g = t := by
  have hp : l.Prime := Fact.out
  let V : Subgroup G := ((Ine P).map (ClassFieldsTheory.R.ep (l ^ n))).comap (ClassFieldsTheory.R.ep (l ^ n))
  obtain ⟨g, rfl⟩ := ClassFieldsTheory.R.modCyclotomicChar_surjective (m := l ^ n) t
  have := ClassFieldsTheory.R.minkowski_mem_of_forall_inertia_le (F := AutomorphyLiftingStatement.cyc (l ^ n)) (V := V) (fun a ha => ⟨1, one_mem _, by
      rw [map_one]; exact (ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.2 ha).symm⟩) (fun Q hQ a ha => by
    by_cases hq : (l : Zb) ∈ Q
    · obtain ⟨s, rfl⟩ := same_bot hp hP hQ hl hq
      exact ⟨_, mem_Ine_smul.1 ha, by simp [mul_comm]⟩
    · refine ⟨1, one_mem _, ?_⟩
      rw [map_one]
      refine (ClassFieldsTheory.R.modCyclotomicChar_eq_one_of_mem_inertia (P := Q) (fun h => hq (hQ.isPrime.mem_of_pow_mem n ?_)) ha).symm
      simpa using h) g
  obtain ⟨i, hi, e⟩ := this
  exact ⟨i, hi, e⟩
lemma continuous_ez : Continuous fun g : G => (ez l g : ℤ_[l]) :=
  Units.continuous_val.comp (cyclotomicCharacter.continuous l ℚ Qb)
theorem cyclotomic_surjective_on_inertia (P : Ideal Zb) (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) (u : ℤ_[l]ˣ) : ∃ g ∈ Ine P, ez l g = u := by
  have hp : l.Prime := Fact.out
  let S : ℕ → Set G := fun n => (Ine P : Set G) ∩ {g | ‖(ez l g : ℤ_[l]) - (u : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(n : ℤ))}
  have cl : ∀ n, IsClosed (S n) := fun n => (LarsenPink.closed_Ine P).inter
    (isClosed_le ((continuous_ez.sub continuous_const).norm) continuous_const)
  have ne : ∀ n, (S n).Nonempty := fun n => by
    obtain ⟨g, hg, e⟩ := exists_mem_Ine_ep_eq (l := l) n hP hl (Units.map (PadicInt.toZModPow n).toMonoidHom u)
    refine ⟨g, hg, ?_⟩
    have h1 : PadicInt.toZModPow n ((ez l g : ℤ_[l]) - (u : ℤ_[l])) = 0 := by
      rw [map_sub, toZModPow_ez_eq_ep, e, sub_eq_zero]; rfl
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow] at h1
    exact (PadicInt.norm_le_pow_iff_mem_span_pow _ n).2 (by simpa using h1)
  have dec : ∀ n, S (n + 1) ⊆ S n := fun n g hg => ⟨hg.1, hg.2.trans (zpow_le_zpow_right₀
    (show (1 : ℝ) ≤ l by exact_mod_cast hp.one_le) (show -((n + 1 : ℕ) : ℤ) ≤ -(n : ℤ) by push_cast; omega))⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S dec ne
    (cl 0).isCompact cl
  have hg := Set.mem_iInter.1 hg
  refine ⟨g, (hg 0).1, Units.ext (sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm ?_ (norm_nonneg _))))⟩
  refine le_of_forall_pos_le_add fun ε h0 => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h0 (show (l : ℝ)⁻¹ < 1 from inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
  have : ‖(ez l g : ℤ_[l]) - (u : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(n : ℤ)) := (hg n).2
  rw [zpow_neg, zpow_natCast, ← inv_pow] at this
  linarith
theorem decomposition_eq_frobenius_pow_mul_inertia_mul_gal (k N : Fld) (P : Ideal Zb) (φ : G) (hk : FiniteDimensional ℚ k) (hN : FiniteDimensional ℚ N)
    (hP : P.IsMaximal) (h : IsFrob k P φ) : φ ∈ AutomorphyLiftingStatement.loc k P ∧ ∀ g ∈ AutomorphyLiftingStatement.loc k P, ∃ (m : ℕ) (i h : G),
      i ∈ Ine P ⊓ Gal k ∧ h ∈ Gal N ∧ g = φ ^ m * i * h := by
  refine ⟨frob_loc h, fun g hg => ?_⟩
  obtain ⟨w, hw, e⟩ := exists_mem_weilGroup_inv_mul_mem_gal N hg
  have hs := frob_dec h hw
  set d := deg k P w
  have := finiteIndex_gal_of_finiteDimensional N
  obtain ⟨r, r0, hr⟩ := (Gal N).exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero φ
  have r1 : (1 : ℤ) ≤ r := by exact_mod_cast r0
  have hm : (0 : ℤ) ≤ d + r * d.natAbs := by
    have : (0 : ℤ) ≤ d + d.natAbs := by omega
    nlinarith [Int.natCast_nonneg d.natAbs]
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hm
  set c : G := (φ ^ r) ^ (-(d.natAbs : ℤ)) with hc
  have cl : c ∈ AutomorphyLiftingStatement.loc k P := zpow_mem (pow_mem (frob_loc h) r) _
  have e1 : φ ^ m * c = φ ^ d := by
    rw [hc, ← zpow_natCast φ m, ← zpow_natCast φ r, ← zpow_mul, ← zpow_add, ← hm]
    congr 1; ring
  refine ⟨m, c * ((φ ^ d)⁻¹ * w) * c⁻¹, c * (w⁻¹ * g), conj_II' cl hs, mul_mem (zpow_mem hr.2 _) e, ?_⟩
  calc g = φ ^ d * ((φ ^ d)⁻¹ * w) * (w⁻¹ * g) := by group
    _ = _ := by rw [← e1]; group
end EllipticTateModule.InertiaCyclotomicReciprocity
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WithZero
open scoped Classical Matrix Pointwise Topology
noncomputable section
namespace EllipticTateModule.InertiaCyclotomicReciprocity
section
variable {k : Type} [Field k] [NumberField k] {v : HeightOneSpectrum (𝓞 k)}
lemma lt_exp {y : FinitePlaceCompletion v} (h : Valued.v y < 1) : Valued.v y ≤ exp (-1 : ℤ) := by
  by_cases y0 : y = 0
  · simp [y0]
  · have n0 : Valued.v y ≠ 0 := (Valuation.ne_zero_iff _).2 y0
    rw [← exp_log n0] at h ⊢
    rw [← exp_zero, exp_lt_exp] at h
    rw [exp_le_exp]; omega
lemma v_nat {p : ℕ} (hv : (p : 𝓞 k) ∈ v.asIdeal) : Valued.v (p : FinitePlaceCompletion v) ≤ exp (-1 : ℤ) := lt_exp (by
  have := (val_alg v ((p : 𝓞 k) : k)).trans_lt ((v.valuation_lt_one_iff_mem _).2 hv)
  simpa using this)
lemma principalUnits_mono₂ {m n : ℤ} (h : m ≤ n) : PrincipalUnits₅ v m ≤ PrincipalUnits₅ v n := fun _ ha =>
  ⟨ha.1, ha.2.trans (exp_le_exp.2 h)⟩
lemma pow_prime_mem_principalUnits_sub_one {p : ℕ} (hp : p.Prime) (hv : (p : 𝓞 k) ∈ v.asIdeal) {m : ℤ} (hm : m ≤ -1) {z : (FinitePlaceCompletion v)ˣ}
    (hz : z ∈ PrincipalUnits₅ v m) : z ^ p ∈ PrincipalUnits₅ v (m - 1) := by
  refine ⟨by simp [hz.1], ?_⟩
  have ht1 : Valued.v ((z : FinitePlaceCompletion v) - 1) ≤ 1 := hz.2.trans (by
    rw [← exp_zero, exp_le_exp]; omega)
  let T : v.adicCompletionIntegers k := ⟨(z : FinitePlaceCompletion v) - 1, ht1⟩
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp T 1
  have e := congrArg (Subtype.val) hr
  have e2 : (z : FinitePlaceCompletion v) ^ p - 1 = ((z : FinitePlaceCompletion v) - 1) ^ p + (p : FinitePlaceCompletion v) * ((z : FinitePlaceCompletion v) - 1) * (r : FinitePlaceCompletion v) := by
    have : ((z : FinitePlaceCompletion v) - 1 + 1) ^ p = ((z : FinitePlaceCompletion v) - 1) ^ p + 1 + (p : FinitePlaceCompletion v) * ((z : FinitePlaceCompletion v) - 1) * (r : FinitePlaceCompletion v) := by
      simpa [T] using e
    rw [sub_add_cancel] at this
    rw [this]; ring
  have hr1 : Valued.v (r : FinitePlaceCompletion v) ≤ 1 := r.2
  have ex : exp (m - 1) = exp m * exp (-1 : ℤ) := by rw [← exp_add]; rfl
  have hm1 : (exp m : WithZero (Multiplicative ℤ)) ≤ exp (-1 : ℤ) := exp_le_exp.2 hm
  obtain ⟨c, rfl⟩ : ∃ c, p = c + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  push_cast
  rw [e2]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [map_pow, pow_add, ex, sq]
    exact (mul_le_mul' (pow_le_one' ht1 c) (mul_le_mul' hz.2 (hz.2.trans hm1))).trans_eq (one_mul _)
  · rw [map_mul, map_mul, ex, mul_comm (exp m)]
    exact (mul_le_of_le_one_right' hr1).trans (mul_le_mul' (v_nat hv) hz.2)
lemma pow_prime_pow_mem_principalUnits {p : ℕ} (hp : p.Prime) (hv : (p : 𝓞 k) ∈ v.asIdeal) {z : (FinitePlaceCompletion v)ˣ} (hz : z ∈ PrincipalUnits₅ v (-1)) (b : ℕ) :
    z ^ p ^ b ∈ PrincipalUnits₅ v (-1 - b) := by
  induction b with
  | zero => simpa using hz
  | succ b ih =>
    rw [pow_succ, pow_mul]
    have := pow_prime_mem_principalUnits_sub_one hp hv (by omega) ih
    convert this using 2
    push_cast; ring
attribute [local instance] Ideal.Quotient.field in
lemma q_int {u : (FinitePlaceCompletion v)ˣ} {n : 𝓞 k} (hn : n ∉ v.asIdeal) (e : (u : FinitePlaceCompletion v) = algebraMap k _ (n : k)) :
    u ^ (Nat.card (𝓞 k ⧸ v.asIdeal) - 1) ∈ PrincipalUnits₅ v (-1) := by
  have := v.isMaximal
  have : Finite (𝓞 k ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  let _ := Fintype.ofFinite (𝓞 k ⧸ v.asIdeal)
  have h1 : Valued.v (u : FinitePlaceCompletion v) = 1 := by
    rw [e, val_alg]; exact (v.valuation_eq_one_iff_notMem (K := k)).2 hn
  have h2 := FiniteField.pow_card_sub_one_eq_one (Ideal.Quotient.mk v.asIdeal n)
    (mt Ideal.Quotient.eq_zero_iff_mem.1 hn)
  rw [← map_pow, ← map_one (Ideal.Quotient.mk v.asIdeal), Ideal.Quotient.eq,
    ← v.valuation_lt_one_iff_mem (K := k)] at h2
  refine ⟨by simp [h1], lt_exp ?_⟩
  rw [Nat.card_eq_fintype_card, Units.val_pow_eq_pow_val, e]
  have := (val_alg v _).trans_lt h2
  simpa using this
lemma q_unit {a : (FinitePlaceCompletion v)ˣ} (ha : a ∈ CompletionUnits v) : a ^ (Nat.card (𝓞 k ⧸ v.asIdeal) - 1) ∈ PrincipalUnits₅ v (-1) := by
  have h1 := mem_completionUnits_iff_valued.1 ha
  obtain ⟨w, hs⟩ := (HeightOneSpectrum.denseRange_algebraMap k v).exists_mem_open
    ((open_le v (-1)).preimage (continuous_const (y := (a : FinitePlaceCompletion v)).sub continuous_id)) ⟨a, by simp⟩
  have hs : Valued.v ((a : FinitePlaceCompletion v) - algebraMap k _ w) ≤ exp (-1 : ℤ) := hs
  have hs' : Valued.v ((a : FinitePlaceCompletion v) - algebraMap k _ w) < 1 := hs.trans_lt (by rw [← exp_zero, exp_lt_exp]; omega)
  have hw : v.valuation k w = 1 := by
    rw [← val_alg, show algebraMap k (FinitePlaceCompletion v) w = a - (a - algebraMap k _ w) by ring]
    rw [Valuation.map_sub_eq_of_lt_left _ (by rwa [h1]), h1]
  obtain ⟨n, d, hab⟩ := v.exists_primeCompl_mul_eq_of_integer (K := k) _ hw.le
  have hd := (v.valuation_eq_one_iff_notMem (K := k)).2 d.2
  change w * ((d : 𝓞 k) : k) = (n : k) at hab
  change v.valuation k ((d : 𝓞 k) : k) = 1 at hd
  have hn : v.valuation k (n : k) = 1 := by rw [← hab, map_mul, hw, hd, mul_one]
  have mk : ∀ y : k, v.valuation k y = 1 → algebraMap k (FinitePlaceCompletion v) y ≠ 0 := fun y hy h => by
    have := val_alg v y
    rw [h, hy, map_zero] at this; exact zero_ne_one this
  let D : (FinitePlaceCompletion v)ˣ := Units.mk0 _ (mk _ hd)
  let M : (FinitePlaceCompletion v)ˣ := Units.mk0 _ (mk _ hn)
  have hc : a * D * M⁻¹ ∈ PrincipalUnits₅ v (-1) := by
    have vD : Valued.v (D : FinitePlaceCompletion v) = 1 := (val_alg v _).trans hd
    have vM : Valued.v (M : FinitePlaceCompletion v) = 1 := (val_alg v _).trans hn
    refine ⟨by simp [h1, vD, vM], ?_⟩
    have e : ((a * D * M⁻¹ : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) - 1 = ((a : FinitePlaceCompletion v) - algebraMap k _ w) * D * (M : FinitePlaceCompletion v)⁻¹ := by
      have : (M : FinitePlaceCompletion v) = algebraMap k _ w * D := by
        simp only [M, D, Units.val_mk0, ← map_mul, hab]
      rw [Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp
      rw [this]; ring
    rw [e, map_mul, map_mul, vD, map_inv₀, vM]; simpa using hs
  have := mul_mem (mul_mem (Subgroup.pow_mem _ hc (Nat.card (𝓞 k ⧸ v.asIdeal) - 1))
    (q_int (u := M) (n := n) ((v.valuation_eq_one_iff_notMem (K := k)).1 hn) rfl))
    (inv_mem (q_int (u := D) (n := d) d.2 rfl))
  convert this using 1
  rw [mul_pow, mul_pow, inv_pow]; group
lemma pw {p : ℕ} (hp : p.Prime) (hv : (p : 𝓞 k) ∈ v.asIdeal) {a : (FinitePlaceCompletion v)ˣ} (ha : a ∈ CompletionUnits v)
    {U : Subgroup (FinitePlaceCompletion v)ˣ} (hU : IsOpen (U : Set (FinitePlaceCompletion v)ˣ)) :
    ∃ b : ℕ, a ^ ((Nat.card (𝓞 k ⧸ v.asIdeal) - 1) * p ^ b) ∈ U := by
  obtain ⟨n, hn⟩ := exists_principalUnits_subset (hU.mem_nhds (one_mem U))
  refine ⟨(-n).toNat, hn ?_⟩
  rw [pow_mul]
  exact principalUnits_mono₂ (by omega) (pow_prime_pow_mem_principalUnits hp hv (q_unit ha) _)
end
theorem inertia_character_pow_eq_one (k : Fld) (A : Type) [CommGroup A] (χ : G → A) (p : ℕ) (P : Ideal Zb) (hk : FiniteDimensional ℚ k)
    (hp : p.Prime) (hP : P.IsMaximal) (hpP : (p : Zb) ∈ P) (hχ : IsOpenKernelHom (AutomorphyLiftingStatement.loc k P) χ) (g : G)
    (hg : g ∈ Ine P ⊓ Gal k) : ∃ b : ℕ, χ g ^ ((normOfPlaceUnder k P - 1) * p ^ b) = 1 := by
  have := numberField_intermediateField k hk
  have := Fact.mk hp
  obtain ⟨hh, N, hN, hker⟩ := hχ
  let x : WeilDeligneTheory.Pt := ptP k hk P hP
  let c : x.D →* A := MonoidHom.mk' (fun g => χ g) fun a b => hh a a.2 b b.2
  let K : Subgroup G := c.ker.map x.D.subtype
  have hKl : K ≤ AutomorphyLiftingStatement.loc k P := by rintro _ ⟨a, -, rfl⟩; exact a.2
  have hK : ∀ a (ha : a ∈ AutomorphyLiftingStatement.loc k P), χ a = 1 → a ∈ K := fun a ha e => ⟨⟨a, ha⟩, e, rfl⟩
  obtain ⟨j, hj⟩ := (PadicHodge.trans p).ex P hP hpP
  have hfd : FiniteDimensional ℚ (k ⊔ N : Fld) := inferInstance
  have op : IsOpen ((K.comap (PadicHodge.res j) : Subgroup (PadicHodge.Γ p)) : Set (PadicHodge.Γ p)) :=
    Subgroup.isOpen_mono (H₁ := PadicHodge.localGaloisComap j (k ⊔ N) P) (fun γ hγ => by
      have h1 : PadicHodge.res j γ ∈ AutomorphyLiftingStatement.loc (k ⊔ N) P := hγ
      have h2 : PadicHodge.res j γ ∈ AutomorphyLiftingStatement.loc k P := ⟨h1.1, Gal_anti le_sup_left h1.2⟩
      exact hK _ h2 (hker _ ⟨h2, Gal_anti le_sup_right h1.2⟩))
      ((PadicHodge.trans p).op P j (k ⊔ N) hj hfd).1
  obtain ⟨k', hk', fd', e⟩ := (PadicHodge.trans p).exact P j k hj hk (K.comap (PadicHodge.res j))
    (fun γ hγ => hKl hγ) op
  have eK : AutomorphyLiftingStatement.loc k' P = K := by
    refine le_antisymm (fun a ha => ?_) (fun a ha => ?_)
    · obtain ⟨γ, rfl⟩ := LarsenPink.res_surj hP hj ha.1
      have : γ ∈ PadicHodge.localGaloisComap j k' P := ha
      rw [e] at this; exact this
    · obtain ⟨γ, rfl⟩ := LarsenPink.res_surj hP hj (hKl ha).1
      have : γ ∈ PadicHodge.localGaloisComap j k' P := by rw [e]; exact ha
      exact this
  let y : WeilDeligneTheory.Pt := ptP k' fd' P hP
  have hab : x.Ab y := ⟨⟨hk', rfl⟩, fun a ha b hb => by
    change _ ∈ AutomorphyLiftingStatement.loc k' P
    rw [eK]
    refine hK _ (mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)) ?_
    have := map_commutatorElement c ⟨a, ha⟩ ⟨b, hb⟩
    simpa [commutatorElement_def, c] using this⟩
  obtain ⟨n, hn⟩ := exists_localNorm_hom hab.1
  have hNm : (n.range : Set x.Kˣ) = x.LocalNormGroup y := Set.ext fun a =>
    ⟨fun ⟨b, e⟩ => ⟨b, by rw [← e, hn]⟩, fun ⟨b, e⟩ => ⟨b, Units.ext (by rw [hn, e])⟩⟩
  have opn := ((ClassFieldsTheory.classFieldTheory_of_reciprocity.le x n.range).1 ⟨y, hab, hNm⟩).1
  have hgW : g ∈ x.W := localInertiaGroup_le_weilGroup hg
  let w : x.W := ⟨g, hgW⟩
  have ha : weilReciprocityMap x w ∈ CompletionUnits x.v := mem_completionUnits_iff_ord.2 ((ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity x w).trans (neg_eq_zero.2 (deg_eq_zero_of_mem_localInertiaGroup (k := k) (P := P) hg)))
  obtain ⟨b, hb⟩ := pw hp ((R.mem_over x.ov).1 hpP) ha opn
  refine ⟨b, ?_⟩
  set m : ℕ := (Nat.card (𝓞 x.k ⧸ x.v.asIdeal) - 1) * p ^ b with hm
  have hq : (normOfPlaceUnder k P - 1) * p ^ b = m := rfl
  rw [hq]
  rw [← map_pow] at hb
  let gm : x.D := ⟨((w ^ m : x.W) : G), weilGroup_le_loc (w ^ m).2⟩
  have s1 : localArtinMap₂ x (weilReciprocityMap x (w ^ m)) = toAb gm⁻¹ := by rw [rec_spec ClassFieldsTheory.classFieldTheory_of_reciprocity x _ gm rfl, toAb_inv]
  have s2 : ((gm⁻¹ : x.D) : G) ∈ y.D := (((phi_spec ClassFieldsTheory.classFieldTheory_of_reciprocity.lr x).2 y hab).1 _ gm⁻¹ s1).2
    (by rw [← hNm]; exact hb)
  have s3 : ((gm⁻¹ : x.D) : G) ∈ K := eK ▸ s2
  obtain ⟨a, ha', e'⟩ := s3
  have s4 : a = gm⁻¹ := Subtype.ext e'
  have s5 : c gm = 1 := by
    have : c gm⁻¹ = 1 := s4 ▸ ha'
    simpa using this
  have s6 : gm = (⟨g, weilGroup_le_loc hgW⟩ : x.D) ^ m := Subtype.ext (by simp [gm, w])
  rw [s6, map_pow] at s5
  exact s5
end EllipticTateModule.InertiaCyclotomicReciprocity
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WithZero
open scoped Classical Matrix Pointwise Topology
noncomputable section
namespace EllipticTateModule.InertiaCyclotomicReciprocity
variable {l : ℕ} [Fact l.Prime]
lemma ex_emb (x : WeilDeligneTheory.Pt) {j : Qb →+* Ql l} (h : PadicHodge.Ind j x.P) : ∃ e, ClassFieldsTheory.T.Emb x j e := by
  obtain ⟨v, τ, H⟩ := R.exists_ellAdicCharacterLocal (j.comp (algebraMap x.k Qb))
  have : x.v = v := by
    have := v.isMaximal
    refine (HeightOneSpectrum.ext (v.isMaximal.eq_of_le x.v.isPrime.ne_top fun a ha => ?_)).symm
    rw [← x.ov]
    exact (h _).2 (H.lt ha)
  subst this
  exact ⟨τ, h, H.1, fun a => congrArg (fun f => f a) H.2⟩
theorem eps_sq (x : WeilDeligneTheory.Pt) (hs : Dec x.P ≤ Gal x.k) {j : Qb →+* Ql l} {e : x.K →+* Ql l} (h : ClassFieldsTheory.T.Emb x j e)
    (w : x.W) (hw : (w : G) ∈ LocalInertiaGroup x.k x.P) : eps l w ^ 2 = e (weilReciprocityMap x w) ^ 2 := by
  let x0 : WeilDeligneTheory.Pt := ptP ⊥ inferInstance x.P x.max
  have hle : x0.IsLocalExtension x := ⟨bot_le, rfl⟩
  obtain ⟨f, hf, -⟩ := WeilDeligneTheory.F.ext x0 x hle
  have h1 := locDeg hle hf
  have hD : x0.D ≤ x.D := fun g hg => ⟨hg.1, hs hg.1⟩
  rw [Subgroup.relIndex_eq_one.2 (show x0.D ≤ x.D from hD)] at h1
  let _ := f.toAlgebra
  have hW := (weil.sub x0 x hle).1
  have mW : (w : G) ∈ x0.W := (hW.le w.2).1
  let w0 : x0.W := ⟨w, mW⟩
  have h0 : ClassFieldsTheory.T.Emb x0 j (e.comp f) := ⟨h.1, h.2.1.comp hf.1, fun a => by
    have hb : (a : Qb) ∈ x.k := (bot_le : (⊥ : Fld) ≤ x.k) a.2
    rw [RingHom.comp_apply, hf.2 a ⟨_, hb⟩ rfl, h.2.2]⟩
  obtain ⟨γ, hγ⟩ := LarsenPink.res_surj x.max h.1 (weilGroup_le_loc w.2).1
  have e1 := ClassFieldsTheory.LA.eps_rec ClassFieldsTheory.classFieldTheory_of_reciprocity h0 rfl (w := w0) hγ.symm ⟨hw.1, (weilGroup_le_loc mW).2⟩
  have e2 := rec_norm ClassFieldsTheory.classFieldTheory_of_reciprocity x0 x hle w0 w rfl
  rw [localNorm_eq₂ hle.1 ((isExt_iff hle.1).1 hf)] at e2
  obtain ⟨c, hc⟩ : ∃ c, algebraMap x0.K x.K c = (weilReciprocityMap x w : x.K) := by
    have : (weilReciprocityMap x w : x.K) ∈ (⊥ : Subalgebra x0.K x.K) := by
      rw [Subalgebra.bot_eq_top_of_finrank_eq_one h1]; trivial
    exact Algebra.mem_bot.1 this
  rw [← hc, Algebra.norm_algebraMap, h1, pow_one] at e2
  rw [← hc, show e (algebraMap x0.K x.K c) = (e.comp f) c from rfl, ← e2, ← e1, ← hγ]
  exact congrArg (· ^ 2) ((PadicHodge.trans l).eps j γ)
end EllipticTateModule.InertiaCyclotomicReciprocity
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WithZero
open scoped Classical Matrix Pointwise Topology
noncomputable section
namespace EllipticTateModule.InertiaCyclotomicReciprocity
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k]
abbrev iq (l : ℕ) [Fact l.Prime] : ℚ_[l] →+* Ql l := algebraMap ℚ_[l] (Ql l)
def At (τ : k →+* ℚ_[l]) (v : HeightOneSpectrum (𝓞 k)) : Prop := ∀ x : 𝓞 k, x ∈ v.asIdeal ↔ ‖τ x‖ < 1
structure IsPadicEmbeddingLift (τ : k →+* ℚ_[l]) (P : Ideal Zb) (j : Qb →+* Ql l) : Prop where
  max : P.IsMaximal
  hl : (l : Zb) ∈ P
  ind : PadicHodge.Ind j P
  ext : ∀ a : k, j a = iq l (τ a)
lemma exists_lift_of_padic_embedding (τ : k →+* ℚ_[l]) : ∃ P j, IsPadicEmbeddingLift τ P j := by
  obtain ⟨j, hj⟩ := R.ext_emb (algebraMap k Qb) ((iq l).comp τ)
  obtain ⟨P, h1, h2, h3⟩ := (PadicHodge.trans l).ind j
  exact ⟨P, j, h1, h2, h3, hj⟩
lemma norm_j {τ : k →+* ℚ_[l]} {j : Qb →+* Ql l} (h : ∀ a : k, j a = iq l (τ a)) (a : k) : ‖j a‖ = ‖τ a‖ := by
  rw [h, norm_algebraMap']
lemma IsPadicEmbeddingLift.under {τ : k →+* ℚ_[l]} {P j} (h : IsPadicEmbeddingLift τ P j) (x : 𝓞 k) : x ∈ P.under (𝓞 k) ↔ ‖τ x‖ < 1 := by
  rw [← norm_j h.ext]
  exact h.ind (algebraMap (𝓞 k) Zb x)
lemma IsPadicEmbeddingLift.over {τ : k →+* ℚ_[l]} {P j} {v : HeightOneSpectrum (𝓞 k)} (h : IsPadicEmbeddingLift τ P j) (a : At τ v) :
    P.under (𝓞 k) = v.asIdeal := Ideal.ext fun x => (h.under x).trans (a x).symm
lemma at_unique {τ τ' : k →+* ℚ_[l]} {v : HeightOneSpectrum (𝓞 k)} (a : At τ v) (a' : At τ' v) : τ = τ' := by
  obtain ⟨P, j, h⟩ := exists_lift_of_padic_embedding τ
  obtain ⟨P', j', h'⟩ := exists_lift_of_padic_embedding τ'
  have := h.max
  have := h'.max
  obtain ⟨g, hg, e⟩ := trans_primes k P P' ((h.over a).trans (h'.over a').symm)
  have i2 : PadicHodge.Ind (j'.comp (g : Qb →+* Qb)) P := by
    have := LarsenPink.Ind.comp h'.ind g
    rwa [e, inv_smul_smul] at this
  obtain ⟨γ, hγ⟩ := LarsenPink.exists_gal h.max h.ind i2
  refine RingHom.ext fun b => (iq l).injective ?_
  have e1 := hγ (b : Qb)
  have e2 : g (b : Qb) = b := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ b.2
  rw [h.ext, show (γ (iq l (τ b))) = iq l (τ b) from γ.commutes _] at e1
  rw [← h'.ext, ← e2]
  exact e1
lemma exists_place_embeddingLiesAt (τ : k →+* ℚ_[l]) : ∃ v : HeightOneSpectrum (𝓞 k), At τ v ∧ (l : 𝓞 k) ∈ v.asIdeal := by
  obtain ⟨P, j, h⟩ := exists_lift_of_padic_embedding τ
  let x := ptP k inferInstance P h.max
  exact ⟨x.v, h.under, (R.mem_over (l := l) x.ov).1 h.hl⟩
lemma ex_at (hs : SplC l k) {v : HeightOneSpectrum (𝓞 k)} (hv : (l : 𝓞 k) ∈ v.asIdeal) :
    ∃ τ : k →+* ℚ_[l], At τ v := by
  obtain ⟨P, hP, ho⟩ := WeilDeligneTheory.exists_over k v
  have hl : (l : Zb) ∈ P := (R.mem_over ho).2 hv
  obtain ⟨j, hj⟩ := (PadicHodge.trans l).ex P hP hl
  let σ : k →+* Ql l := j.comp (algebraMap k Qb)
  have hr : ∀ a, σ a ∈ (iq l).range := fun a => by
    have : σ a ∈ (⊥ : IntermediateField ℚ_[l] (Ql l)) := (InfiniteGalois.mem_bot_iff_fixed _).2 fun γ => by
      have h1 : PadicHodge.res j γ ∈ Dec P := ((PadicHodge.trans l).range P j hj) ▸ ⟨γ, rfl⟩
      have h2 : PadicHodge.res j γ (a : Qb) = a := (IntermediateField.mem_fixingSubgroup_iff _ _).1 (hs P hP hl h1) _ a.2
      have := PadicHodge.res_spec j γ (a : Qb)
      rw [h2] at this
      exact this.symm
    exact IntermediateField.mem_bot.1 this
  let E := RingEquiv.ofBijective (iq l).rangeRestrict
    ⟨fun a b h => (iq l).injective (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
  let τ : k →+* ℚ_[l] := (E.symm : _ →+* _).comp (σ.codRestrict (iq l).range hr)
  have e : ∀ a : k, j a = iq l (τ a) := fun a =>
    (congrArg Subtype.val (E.apply_symm_apply (σ.codRestrict (iq l).range hr a))).symm
  exact ⟨τ, fun x => by rw [← ho, ← norm_j e]; exact hj (algebraMap (𝓞 k) Zb x)⟩
lemma prod_S {A : Type} [CommGroup A] (hs : SplC l k) (F : HeightOneSpectrum (𝓞 k) → A) (f : (k →+* ℚ_[l]) → A)
    (h : ∀ τ v, At τ v → (l : 𝓞 k) ∈ v.asIdeal → F v = f τ) : ∏ v ∈ R.PlacesOverPrime₅ k l, F v = ∏ᶠ τ, f τ := by
  choose pl h1 h2 using exists_place_embeddingLiesAt (k := k) (l := l)
  have inj : Function.Injective pl := fun a b e => at_unique (h1 a) (e ▸ h1 b)
  have : Finite (k →+* ℚ_[l]) := Finite.of_injective
    (fun τ => (⟨pl τ, mem_Sl.2 (h2 τ)⟩ : {v // v ∈ R.PlacesOverPrime₅ k l})) fun a b e => inj (congrArg Subtype.val e)
  have := Fintype.ofFinite (k →+* ℚ_[l])
  rw [finprod_eq_prod_of_fintype]
  refine (Finset.prod_bij (fun τ _ => pl τ) (fun τ _ => mem_Sl.2 (h2 τ)) (fun a _ b _ e => inj e)
    (fun v hv => ?_) fun τ _ => (h τ _ (h1 τ) (h2 τ)).symm).symm
  obtain ⟨τ, hτ⟩ := ex_at hs (mem_Sl.1 hv)
  exact ⟨τ, Finset.mem_univ _, HeightOneSpectrum.ext (Ideal.ext fun x => (h1 τ x).trans (hτ x).symm)⟩
end EllipticTateModule.InertiaCyclotomicReciprocity
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WithZero
open scoped Classical Matrix Pointwise Topology
noncomputable section
namespace EllipticTateModule.InertiaCyclotomicReciprocity
lemma val_gen {k : Fld} [NumberField k] {v : HeightOneSpectrum (𝓞 k)} {r : 𝓞 k} {h : ℕ} (r0 : r ≠ 0)
    (hr : Ideal.span {r} = v.asIdeal ^ h) (r1 : (r : k) ≠ 0) :
    od (evI v (principalIdele₄ k (Units.mk0 (r : k) r1))) = h ∧
      ∀ w, w ≠ v → evI w (principalIdele₄ k (Units.mk0 (r : k) r1)) ∈ CompletionUnits w := by
  have e : ∀ w : HeightOneSpectrum (𝓞 k), Valued.v (evI w (principalIdele₄ k (Units.mk0 (r : k) r1)) : FinitePlaceCompletion w) =
      w.intValuation r := fun w => (val_alg w _).trans (w.valuation_of_algebraMap r)
  refine ⟨completion_ord_eq_iff.2 ?_, fun w hw => mem_completionUnits_iff_valued.2 ?_⟩
  · rw [e, v.intValuation_if_neg r0, hr, Associates.mk_pow, Associates.count_pow
      (Associates.mk_ne_zero.2 v.ne_bot) v.associates_irreducible, Associates.count_self v.associates_irreducible,
      mul_one]
  · rw [e, HeightOneSpectrum.intValuation_eq_one_iff]
    intro hm
    have := w.isPrime
    have : v.asIdeal ≤ w.asIdeal := Ideal.IsPrime.le_of_pow_le (hr ▸ (Ideal.span_singleton_le_iff_mem _).2 hm)
    exact hw (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top this).symm)
theorem recM : T.CyclotomicPowerReciprocity := by
  intro l _ k A _ e χ n N h π P₀ φ hk hs hχ hl hN hP₀ hl₀ hφ hπ
  have := numberField_intermediateField k hk
  obtain ⟨hh, M, hM, hker⟩ := hχ
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  let c : Gal k →* A := MonoidHom.mk' (fun g => χ g) fun a b => hh a a.2 b b.2
  have co : IsOpen (c.ker : Set (Gal k)) := Subgroup.isOpen_mono (H₁ := (Gal M).subgroupOf (Gal k))
    (fun g hg => hker g ⟨g.2, hg⟩) ((isOpen_Gal M).preimage continuous_subtype_val)
  have cc : Continuous c := continuous_of_continuousAt_one c (by
    rw [ContinuousAt, nhds_discrete A, Filter.tendsto_pure]
    exact Filter.eventually_of_mem (co.mem_nhds (one_mem _)) fun g hg => by simpa using hg)
  obtain ⟨c1, c2, -, c4⟩ := (hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity weil).spec k A c cc
  have hl4 : ∀ v P hP ho (w : WW k P), hecke k c (atF v (weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ w)) = χ w :=
    fun v P hP ho w => c4 v P hP ho w ⟨w, (weilGroup_le_loc w.2).2⟩ _ rfl (localIdele_spec _ _)
  let μ : IdeleGroup₄ k →* A := hecke k c ^ (2 * N)
  have μa : ∀ a, μ a = hecke k c a ^ (2 * N) := fun _ => rfl
  have inf : ∀ a : IdeleGroup₄ k, μ (a.1, 1) = 1 := fun a => by rw [μa, pow_mul, hecke_sq ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k cc, one_pow]
  obtain ⟨v₀, ho₀⟩ : ∃ v₀ : HeightOneSpectrum (𝓞 k), P₀.under (𝓞 k) = v₀.asIdeal := ⟨(ptP k hk P₀ hP₀).v, rfl⟩
  rw [ho₀] at hπ
  let x₀ : WeilDeligneTheory.Pt := ⟨k, inferInstance, v₀, P₀, hP₀, ho₀⟩
  have r0 : π ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h v₀.ne_bot (hπ.symm.trans (Ideal.span_singleton_eq_bot.2 rfl))
  have r1 : (π : k) ≠ 0 := by simpa using r0
  obtain ⟨od0, odv⟩ := val_gen (v := v₀) r0 hπ r1
  set u0 : kˣ := Units.mk0 (π : k) r1
  have unr : ∀ v P hP ho (w : WW k P), v ≠ v₀ → weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ w = evI v (principalIdele₄ k u0) →
      (w : G) ∈ LocalInertiaGroup k P := fun v P hP ho w hv hw => (deg_eq_zero w.2).1 (neg_eq_zero.1
        ((ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity ⟨k, inferInstance, v, P, hP, ho⟩ w).symm.trans (by rw [hw]; exact odv v hv)))
  have hv₀ : v₀ ∉ PlacesOverPrime₅ k l := fun m => hl₀ ((mem_over ho₀).2 (mem_Sl.1 m))
  have pf := prod_formula (μ := μ) (c1.pow _) (insert v₀ (PlacesOverPrime₅ k l)) (a := principalIdele₄ k u0) (inf _) fun v hv => by
    rw [Finset.mem_insert, not_or] at hv
    obtain ⟨P, hP, ho⟩ := WeilDeligneTheory.exists_over k v
    obtain ⟨w, hw⟩ := rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity ⟨k, inferInstance, v, P, hP, ho⟩ (evI v (principalIdele₄ k u0))
    have hI := unr v P hP ho w hv.1 hw
    rw [← hw, μa, hl4, mul_comm, pow_mul, hN P hP (fun m => hv.2 (mem_Sl.2 ((mem_over ho).1 m))) w hI, one_pow]
  rw [μa, c2, one_pow, Finset.prod_insert hv₀] at pf
  have t0 : μ (atF v₀ (evI v₀ (principalIdele₄ k u0))) = (χ φ ^ (2 * N * h))⁻¹ := by
    obtain ⟨w, hw⟩ := rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity x₀ (evI v₀ (principalIdele₄ k u0))
    have hd : deg k P₀ w = -h := by
      have := ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity x₀ w; rw [hw, od0] at this; change (h : ℤ) = -deg k P₀ w at this; omega
    have hσ := frob_dec hφ w.2
    have e1 : (⟨w, (weilGroup_le_loc w.2).2⟩ : Gal k) = ⟨φ, hφ.1⟩ ^ (deg k P₀ w) * ⟨_, hσ.2⟩ := Subtype.ext (by simp)
    have e2 := congrArg c e1
    rw [map_mul, map_zpow] at e2
    change χ w = χ φ ^ deg k P₀ w * χ ((φ ^ deg k P₀ w)⁻¹ * w) at e2
    rw [← hw, μa, hl4 v₀ P₀ hP₀ ho₀ w, e2, hd, mul_pow,
      show χ ((φ ^ (-(h : ℤ)))⁻¹ * w) ^ (2 * N) = 1 by
        rw [← hd, mul_comm, pow_mul, hN P₀ hP₀ hl₀ _ ⟨hσ.1, hσ.2⟩, one_pow],
      mul_one, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_neg]
    congr 1; push_cast; ring
  have ne0 : ∀ (τ : k →+* ℚ_[l]) v, (l : 𝓞 k) ∈ v.asIdeal → v ≠ v₀ := fun τ v hlv e =>
    hl₀ ((mem_over ho₀).2 (e ▸ hlv))
  have hn1 : ∀ τ : k →+* ℚ_[l], ‖τ π‖ = 1 := fun τ => by
    obtain ⟨v, hv, hlv⟩ := exists_place_embeddingLiesAt τ
    have h1 : ‖τ π‖ ≤ 1 := by
      have := R.norm_int ((iq l).comp τ) π
      rwa [RingHom.comp_apply, norm_algebraMap'] at this
    refine le_antisymm h1 (not_lt.1 fun h2 => ?_)
    have h3 : Valued.v ((evI v (principalIdele₄ k u0) : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) = 1 := mem_completionUnits_iff_valued.1 (odv v (ne0 τ v hlv))
    exact (v.valuation_eq_one_iff_notMem (K := k)).1 ((val_alg v _).symm.trans h3) ((hv π).2 h2)
  refine ⟨fun τ => PadicInt.mkUnits (hn1 τ), fun τ => rfl, ?_⟩
  have tl := prod_S hs (fun v => μ (atF v (evI v (principalIdele₄ k u0))))
    (fun τ => e (PadicInt.mkUnits (hn1 τ)) ^ (2 * N * n τ)) fun τ v hv hlv => by
    obtain ⟨P, j, hL⟩ := exists_lift_of_padic_embedding τ
    have ho := hL.over hv
    let x : WeilDeligneTheory.Pt := ⟨k, inferInstance, v, P, hL.max, ho⟩
    obtain ⟨w, hw⟩ := rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity x (evI v (principalIdele₄ k u0))
    have hI := unr v P hL.max ho w (ne0 τ v hlv) hw
    have hχw := hl τ P hL.max hL.hl hL.under w hI.1
    obtain ⟨e', he'⟩ := ex_emb x hL.ind
    have sq := eps_sq x (hs P hL.max hL.hl) he' w hI
    have e3 : e' (weilReciprocityMap x w) = iq l (τ π) := by
      rw [hw]
      exact (he'.2.2 (π : k)).trans (hL.ext (π : k))
    rw [e3] at sq
    have ez2 : ez l w ^ 2 = PadicInt.mkUnits (hn1 τ) ^ 2 := by
      have sq' : iq l ((ez l w : ℤ_[l]) : ℚ_[l]) ^ 2 = iq l (τ π) ^ 2 := sq
      refine Units.ext (Subtype.ext ((iq l).injective ?_))
      simp only [Units.val_pow_eq_pow_val, PadicInt.coe_pow, map_pow]
      exact sq'
    have e4 : e (ez l w) ^ 2 = e (PadicInt.mkUnits (hn1 τ)) ^ 2 := by rw [← map_pow, ez2, map_pow]
    change μ (atF v (evI v (principalIdele₄ k u0))) = _
    rw [← hw, μa, hl4 v P hL.max ho w, hχw]
    calc (e (ez l w) ^ n τ) ^ (2 * N) = (e (ez l w) ^ 2) ^ ((N : ℤ) * n τ) := by
          rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast (e (ez l w)) 2, ← zpow_mul]
          congr 1; push_cast; ring
      _ = (e (PadicInt.mkUnits (hn1 τ)) ^ 2) ^ ((N : ℤ) * n τ) := by rw [e4]
      _ = _ := by
          rw [← zpow_natCast, ← zpow_mul]
          congr 1; push_cast; ring
  rw [t0, tl] at pf
  exact inv_mul_eq_one.1 pf.symm
end EllipticTateModule.InertiaCyclotomicReciprocity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F
noncomputable section
namespace EllipticTateModule
theorem rec : T.CyclotomicPowerReciprocity := InertiaCyclotomicReciprocity.recM
theorem ine : T.AbelianInertiaImages := by
  refine ⟨fun k A _ χ p P hk hp hP hpP hχ g hg => InertiaCyclotomicReciprocity.inertia_character_pow_eq_one k A χ p P hk hp hP hpP hχ g hg,
    fun l _ P hP hl u => InertiaCyclotomicReciprocity.cyclotomic_surjective_on_inertia P hP hl u, fun k P hk hP => ?_,
    fun k N P φ hk hN hP h => InertiaCyclotomicReciprocity.decomposition_eq_frobenius_pow_mul_inertia_mul_gal k N P φ hk hN hP h⟩
  have := InertiaCyclotomicReciprocity.numberField_intermediateField k hk
  exact exists_frob k P
end EllipticTateModule
end
end
