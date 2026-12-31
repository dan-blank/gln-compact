import Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Functoriality.SmallRank.Statements.FontaineMazur.CrystallineCompatibleSystems
import Functoriality.SmallRank.Statements.FontaineMazur.ParallelEvenWeight
section
open Ideal PadicHodge
open scoped Nat
noncomputable section
namespace TotallyRealModularity.H.k
section
variable {R S : Type} [CommRing R] [CommRing S] (p : ℕ)
def IsScaledPadicLogarithm (x L : R) : Prop := ∀ n, (p : R) ^ (2 * n + 3) ∣ x ^ p ^ n - 1 - (p : R) ^ (n + 2) * L
variable {p} {x y L M : R}
theorem IsScaledPadicLogarithm.map (f : R →+* S) (h : IsScaledPadicLogarithm p x L) : IsScaledPadicLogarithm p (f x) (f L) := fun n => by
  simpa using map_dvd f (h n)
theorem IsScaledPadicLogarithm.mul (h : IsScaledPadicLogarithm p x L) (h' : IsScaledPadicLogarithm p y M) : IsScaledPadicLogarithm p (x * y) (L + M) := fun n => by
  obtain ⟨a, ha⟩ := h n
  obtain ⟨b, hb⟩ := h' n
  refine ⟨a + b + p * (L + p ^ (n + 1) * a) * (M + p ^ (n + 1) * b), ?_⟩
  rw [mul_pow, eq_add_of_sub_eq (eq_add_of_sub_eq ha), eq_add_of_sub_eq (eq_add_of_sub_eq hb)]
  ring
theorem IsScaledPadicLogarithm.uq (tf : ∀ z : R, p * z = 0 → z = 0) (hs : ∀ z : R, (∀ n, (p : R) ^ n ∣ z) → z = 0)
    (h : IsScaledPadicLogarithm p x L) (h' : IsScaledPadicLogarithm p x M) : L = M := by
  have c : ∀ (n : ℕ) (z : R), (p : R) ^ n * z = 0 → z = 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => exact fun z e => ih z (tf _ (by linear_combination e))
  refine sub_eq_zero.1 (hs _ fun n => ?_)
  obtain ⟨a, ha⟩ := h n
  obtain ⟨b, hb⟩ := h' n
  exact ⟨p * (b - a), sub_eq_zero.1 (c (n + 2) _ (by linear_combination hb - ha))⟩
theorem exL [IsAdicComplete (span {(p : R)}) R] (h : (p : R) ^ 2 ∣ x - 1) :
    ∃ L u, IsScaledPadicLogarithm p x L ∧ IsUnit u ∧ (p : R) ^ 2 * L = (x - 1) * u := by
  obtain ⟨z, hz⟩ := h
  have st : ∀ (n : ℕ) (u : R), ∃ u', (p : R) ^ (n + 1) ∣ u' - u ∧ (x ^ p ^ n = 1 + (p : R) ^ (n + 2) * z * u →
      x ^ p ^ (n + 1) = 1 + (p : R) ^ (n + 3) * z * u') := fun n u => by
    obtain ⟨c, hc⟩ := sq_dvd_add_pow_sub_sub ((p : R) ^ (n + 2) * z * u) 1 p
    refine ⟨u + p ^ (n + 1) * (z * u ^ 2 * c), by simp, fun e => ?_⟩
    rw [pow_succ p, pow_mul, e]
    simp only [one_pow] at hc
    linear_combination hc
  choose f f1 f2 using st
  let u : ℕ → R := fun n => Nat.rec 1 f n
  have u1 : ∀ n, x ^ p ^ n = 1 + (p : R) ^ (n + 2) * z * u n := fun n => by
    induction n with
    | zero => simp only [u, Nat.rec_zero, pow_zero, pow_one]; linear_combination hz
    | succ n ih => exact f2 n _ ih
  obtain ⟨v, hv⟩ := prec_dvd (p : R) u fun n => (pow_dvd_pow _ n.le_succ).trans (f1 n _)
  have hv' : ∀ n, (p : R) ^ (n + 1) ∣ v - u n := fun n => by
    simpa using dvd_add (hv (n + 1)) (show _ ∣ u (n + 1) - u n from f1 n (u n))
  refine ⟨z * v, v, fun n => ?_, ?_, by rw [hz]; ring⟩
  · obtain ⟨c, hc⟩ := hv' n
    exact ⟨-(z * c), by rw [u1]; linear_combination -(p : R) ^ (n + 2) * z * hc⟩
  · simpa using unit_one_add (span {(p : R)}) (x := v - 1) (mem_span_singleton.2 (by simpa [u] using hv' 0))
end

variable {p : ℕ} [Fact p.Prime]
variable (p) in
abbrev iC : Ainf p →+* Acris p := algebraMap _ _
theorem acris_eq_zero_of_p_mul_eq_zero (z : Acris p) (h : p * z = 0) : z = 0 :=
  isCpl_cc_span_p.nzd (fun x e => Subtype.ext (by
    have hp : IsUnit (p : AinfP p) := by
      simpa using IsLocalization.Away.algebraMap_isUnit (S := AinfP p) (p : Ainf p)
    exact hp.mul_right_eq_zero.1 (by simpa using congrArg Subtype.val e))) z (by simpa using h)
def IsOneModPFlat₂ (e : Fl p) : Prop := pb p ∣ e - 1
theorem IsOneModPFlat₂.mul {e e' : Fl p} (h : IsOneModPFlat₂ e) (h' : IsOneModPFlat₂ e') : IsOneModPFlat₂ (e * e') := by
  simpa [IsOneModPFlat₂, mul_sub] using dvd_add (h'.mul_left e) h
theorem IsOneModPFlat₂.pow {e : Fl p} (h : IsOneModPFlat₂ e) (n : ℕ) : IsOneModPFlat₂ (e ^ n) := h.trans (sub_one_dvd_pow_sub_one e n)
theorem levelCoprimality_iff_norm_sub_one_le {e : Fl p} : IsOneModPFlat₂ e ↔ nF (e - 1) ≤ ‖(p : ℂ_[p])‖ := by simpa [IsOneModPFlat₂] using pb_pow_dvd_iff_nF_le 1 (e - 1)
theorem IsOneModPFlat₂.σ {e : Fl p} (h : IsOneModPFlat₂ e) (g : Γ p) : IsOneModPFlat₂ (σF g e) := by
  rw [levelCoprimality_iff_norm_sub_one_le] at h ⊢
  rwa [← tiltNorm_galois₃ g, map_sub, map_one] at h
theorem levelCoprimality_of_untilt_eq_one {e : Fl p} (h : e.untilt = 1) : IsOneModPFlat₂ e := by
  rw [levelCoprimality_iff_norm_sub_one_le, coeff0_iff', h]; simp
theorem IsOneModPFlat₂.dvd {e : Fl p} (h : IsOneModPFlat₂ e) : (p : Acris p) ^ 2 ∣ iC p (tm e) ^ p ^ 2 - 1 := by
  obtain ⟨w, hw⟩ := h
  have hp := (Fact.out : p.Prime)
  obtain ⟨γ, hγ⟩ := ex_γ (θ_xi (p := p)) p
  have h1 : (p : Acris p) ∣ iC p (xi p) ^ p := by
    have := congrArg (cc p) hγ
    rw [map_mul, map_natCast, map_pow] at this
    exact this ▸ (Nat.cast_dvd_cast (Nat.dvd_factorial hp.pos le_rfl)).mul_right _
  have h2 : (p : Ainf p) ∣ tm e ^ p - 1 - (-xi p * tm w) ^ p := (p_dvd_iff _).2 (by
    rw [map_sub, map_sub, map_pow, map_pow, map_mul, map_neg, c0_xi, coeffZero_teichmuller, coeffZero_teichmuller, map_one, neg_neg, ← hw,
      sub_pow_char, one_pow, sub_self])
  have h3 := map_dvd (iC p) h2
  rw [map_natCast, map_sub, map_sub, map_pow, map_one, map_pow, map_mul, map_neg, mul_pow, neg_pow] at h3
  have h4 := dvd_sub_pow_of_dvd_sub (a := iC p (tm e) ^ p) (b := 1)
    (by simpa using dvd_add h3 ((h1.mul_left ((-1) ^ p)).mul_right (iC p (tm w) ^ p))) 1
  simpa [← pow_mul, sq] using h4
def lam (e : Fl p) : Acris p := Classical.epsilon (IsScaledPadicLogarithm p (iC p (tm e) ^ p ^ 2))
theorem IsOneModPFlat₂.ex {e : Fl p} (h : IsOneModPFlat₂ e) : IsScaledPadicLogarithm p (iC p (tm e) ^ p ^ 2) (lam e) :=
  have := acris_isAdicComplete_span_p (p := p); Classical.epsilon_spec ((exL h.dvd).imp fun _ ⟨_, a⟩ => a.1)
theorem IsOneModPFlat₂.eq {e : Fl p} (h : IsOneModPFlat₂ e) {L} (a : IsScaledPadicLogarithm p (iC p (tm e) ^ p ^ 2) L) : lam e = L :=
  h.ex.uq acris_eq_zero_of_p_mul_eq_zero (fun _ => C_haus) a
theorem lam_mul {e e' : Fl p} (h : IsOneModPFlat₂ e) (h' : IsOneModPFlat₂ e') : lam (e * e') = lam e + lam e' :=
  (h.mul h').eq (by simpa only [tiltTeichmuller_mul, map_mul, mul_pow] using h.ex.mul h'.ex)
theorem lam_pow {e : Fl p} (h : IsOneModPFlat₂ e) (n : ℕ) : lam (e ^ n) = n * lam e := by
  induction n with
  | zero => simpa using lam_mul (h.pow 0) (h.pow 0)
  | succ n ih => rw [pow_succ, lam_mul (h.pow n) h, ih]; push_cast; ring
theorem lam_σ {e : Fl p} (h : IsOneModPFlat₂ e) (g : Γ p) : extA (good_σ g) (lam e) = lam (σF g e) :=
  ((h.σ g).eq (by simpa only [map_pow, ainfExtension_algebraMap_of_good, galois_teichmuller_ainf] using h.ex.map (extA (good_σ g)))).symm
theorem lam_unit {e : Fl p} (h : e.untilt = 1) (h1 : e ≠ 1) : IsUnit (algebraMap _ (Bcris p) (lam e)) := by
  have := acris_isAdicComplete_span_p (p := p)
  obtain ⟨L, u, a, b, c⟩ := exL (levelCoprimality_of_untilt_eq_one h).dvd
  have m : iC p (tm e) ^ p ^ 2 - 1 ∈ muMon p := ⟨tm (e ^ p ^ 2) - 1, Submonoid.subset_closure
    ⟨_, by rw [map_pow, h, one_pow], fun z => h1 (by rw [← tiltRoot_apply_pow 2 e, z, map_one]), rfl⟩, by simp [tiltTeichmuller_pow]⟩
  have := (IsLocalization.map_units (Bcris p) ⟨_, m⟩).mul (b.map (algebraMap _ (Bcris p)))
  rw [← map_mul, ← c, map_mul] at this
  exact (levelCoprimality_of_untilt_eq_one h).eq a ▸ isUnit_of_mul_isUnit_right this
theorem unit_of {e : Fl p} (h : e.untilt = 1) : IsUnit e := (integerTilt_isUnit_iff_tiltNorm_eq_one e).2 (by simp [nF, h])
theorem lam_eq {ε e : Fl p} (h1 : ε.untilt = 1) (a : ℤ_[p]) (h : ∀ k : ℕ,
    (rt k e).untilt = (rt k ε).untilt ^ (PadicInt.toZModPow k a).val) :
    lam e = iC p (algebraMap _ _ a) * lam ε := by
  refine sub_eq_zero.1 (C_haus fun k => ?_)
  obtain ⟨u, hu⟩ := (unit_of h1).exists_right_inv
  set n := (PadicInt.toZModPow k a).val with hn
  have h2 : (rt k (e * u ^ n)).untilt = 1 := by
    rw [map_mul, map_mul, h, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← mul_pow, hu]; simp
  have h3 : e = ε ^ n * rt k (e * u ^ n) ^ p ^ k := by
    rw [tiltRoot_pow₂, mul_left_comm, ← mul_pow, hu]; simp
  have h4 : a - n ∈ RingHom.ker (PadicInt.toZModPow k) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, hn, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, mem_span_singleton] at h4
  obtain ⟨c, hc⟩ := h4
  rw [h3, lam_mul ((levelCoprimality_of_untilt_eq_one h1).pow _) ((levelCoprimality_of_untilt_eq_one h2).pow _), lam_pow (levelCoprimality_of_untilt_eq_one h1), lam_pow (levelCoprimality_of_untilt_eq_one h2),
    sub_eq_iff_eq_add'.1 hc]
  exact ⟨lam (rt k (e * u ^ n)) - iC p (algebraMap _ _ c) * lam ε, by
    simp only [map_add, map_mul, map_pow, map_natCast]; push_cast; ring⟩
theorem exists_pow_levelCoprimality {x : Fl p} (hx : nF x = 1) : ∃ M, 0 < M ∧ IsOneModPFlat₂ (x ^ M) := by
  obtain ⟨r, ⟨n, hn, e⟩, hr⟩ := exists_residue_rep_tiltNorm_sub_lt_one x
  have hp := (Fact.out : p.Prime)
  have q1 : 1 < p ^ n := Nat.one_lt_pow hn.ne' hp.one_lt
  have r0 : r ≠ 0 := fun z => by simp [z, hx] at hr
  have r1 : r ^ (p ^ n - 1) = 1 := mul_right_cancel₀ r0 (by rw [← pow_succ, Nat.sub_add_cancel q1.le, e, one_mul])
  obtain ⟨N, hN⟩ := exists_pb_dvd_pow_of_nF_lt_one hr
  refine ⟨(p ^ n - 1) * p ^ N, Nat.mul_pos (by omega) (pow_pos hp.pos _), hN.trans ?_⟩
  have : x ^ ((p ^ n - 1) * p ^ N) - 1 = (x ^ (p ^ n - 1) - r ^ (p ^ n - 1)) ^ p ^ N := by
    rw [sub_pow_char_pow, r1, one_pow, pow_mul]
  rw [this]
  exact (pow_dvd_pow _ (self_le_prime_pow N)).trans (pow_dvd_pow_of_dvd (sub_dvd_pow_sub_pow _ _ _) _)
theorem per {ε x : Fl p} (h1 : ε.untilt = 1) (hx : nF x = 1) : ∃ (M : ℕ) (L : Acris p), 0 < M ∧
    ∀ (g : Γ p) (a : ℤ_[p]), (∀ k, σO g (rt k x).untilt =
      (rt k ε).untilt ^ (PadicInt.toZModPow k a).val * (rt k x).untilt) →
    extA (good_σ g) L = L + M * (iC p (algebraMap _ _ a) * lam ε) := by
  obtain ⟨M, hM, s⟩ := exists_pow_levelCoprimality hx
  obtain ⟨u, hu⟩ := ((integerTilt_isUnit_iff_tiltNorm_eq_one x).2 hx).exists_right_inv
  refine ⟨M, lam (x ^ M), hM, fun g a h => ?_⟩
  have h2 : ∀ k, (rt k (σF g x * u)).untilt = (rt k ε).untilt ^ (PadicInt.toZModPow k a).val := fun k => by
    rw [map_mul, map_mul, rt_galois_comm, untilt_σF, h, mul_assoc, ← map_mul, ← map_mul, hu]; simp
  have h3 : IsOneModPFlat₂ (σF g x * u) := levelCoprimality_of_untilt_eq_one (by simpa [tiltRoot_zero, h1] using h2 0)
  rw [lam_σ s, map_pow, show σF g x = x * (σF g x * u) by rw [mul_left_comm, hu, mul_one], mul_pow,
    lam_mul s (h3.pow M), lam_pow h3, lam_eq h1 a h2]
end TotallyRealModularity.H.k
end
end
section
open Ideal PadicHodge PadicHodge.W PadicHodge.G Matrix
open scoped TensorProduct
noncomputable section
namespace TotallyRealModularity.H.k
variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)} {ρ : LRep p 2}
theorem tmap_tmul_acris (g : Γ p) (a : Qp p) (L : Acris p) :
    algClosureTensorMap (σB g) (a ⊗ₜ[ℤ_[p]] cB L) = a ⊗ₜ[ℤ_[p]] cB (extA (good_σ g) L) := by
  simp only [algClosureTensorMap, Algebra.TensorProduct.map_tmul, σB, extendBcris_acrisToBcris]; rfl
theorem tmul_acris_padicInt_mul (a : Qp p) (z : ℤ_[p]) (L : Acris p) : a ⊗ₜ[ℤ_[p]] cB (iC p (algebraMap _ _ z) * L) =
    algebraMap (Qp p) _ (a * algebraMap _ _ z) * (1 : Qp p) ⊗ₜ[ℤ_[p]] cB L := by
  rw [map_mul, show cB (iC p (algebraMap _ _ z)) = algebraMap _ _ z from rfl, ← Algebra.smul_def,
    ← TensorProduct.smul_tmul, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.smul_def]
  simp [mul_comm]
theorem mat {K T : Type} [Field K] [CommRing T] [Algebra K T] (τ : Tˣ) (b : T) : ∃ W : GL (Fin 2) T,
    ∀ (s : T →ₐ[K] T) (c e : K), e ≠ 0 → s τ = algebraMap K T e * τ → s b = b + algebraMap K T c * τ →
      !![1, c * e⁻¹; 0, e⁻¹].map (algebraMap K T) * W.val.map s = W.val := by
  refine ⟨⟨!![1, -b; 0, τ.val], !![1, b * τ⁻¹.val; 0, τ⁻¹.val], ?_, ?_⟩, fun s c e e0 h1 h2 => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply]
  · have u : algebraMap K T e⁻¹ * algebraMap K T e = 1 := by rw [← map_mul, inv_mul_cancel₀ e0, map_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, h1, h2]
    · linear_combination algebraMap K T c * τ * u
    · linear_combination τ * u
end TotallyRealModularity.H.k
end
end
section

open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St AutomorphyLifting.LiftingStatements

noncomputable section
namespace TotallyRealModularity.PrimeFieldDeRhamLemmas
variable {p : ℕ} [Fact p.Prime]

theorem p_zero : ((p : ℕ) : ladicResidueField p) = 0 := by
  rw [← map_natCast (IsLocalRing.residue (LadicAlgClValuationRing p)), IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff, ← (Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one]
  show Valued.v ((p : ℕ) : Ql p) < 1
  rw [PadicAlgCl.valuation_p]
  have := (Fact.out : p.Prime).one_lt
  rw [one_div]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast this)

theorem deRham_of_crystalline_restrict {F F' : Fld} [NumberField F] (le : F ≤ F') {r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)} (hr : IsRep F (gen r))
    {P : Ideal Zb} {j : Qb →+* Ql p} (hj : Ind j P) (c : IsCrystallineRep (localGaloisSubgroup j F' P) (pullbackToLocalGalois j (gen r))) :
    IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j (gen r)) := by
  have o : IsContinuousRepOnOpenSubgroup (localGaloisSubgroup j F P) (pullbackToLocalGalois j (gen r)) :=
    ⟨LarsenPink.isOpen_localGaloisSubgroup hj F, fun a ha b hb => by
      simp only [pullbackToLocalGalois, map_mul]; exact hr.1 _ ha.2 _ hb.2,
      hr.2.comp (LarsenPink.res_cont j).continuousOn fun _ a => a.2⟩
  exact ((PadicHodge.local_admissibility_laws p).desc 2 (localGaloisSubgroup j F P) (localGaloisSubgroup j F' P) _ (fun g hg => ⟨hg.1, fun x => hg.2 ⟨x, le x.2⟩⟩) o).1
    ((PadicHodge.local_admissibility_laws p).cris_dR _ _ _ c)

end TotallyRealModularity.PrimeFieldDeRhamLemmas

end
end
