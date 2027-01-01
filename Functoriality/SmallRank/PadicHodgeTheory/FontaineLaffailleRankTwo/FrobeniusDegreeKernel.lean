import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.UnramifiedGradedModules
import Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.DeformedFamily
import Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Integrality
import Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Freeness
import Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Realisation
section
open Polynomial PadicHodge PadicHodge.Z TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations
open scoped Classical
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.e
variable {p : ℕ} [Fact p.Prime]
theorem ex_root {n : ℕ} (n0 : 0 < n) : ∃ (N : ℕ) (z : Fl p), N + 1 = p ^ n ∧ 0 < N ∧ IsPrimitiveRoot z N ∧ IsFrobeniusPeriodic z := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨N, hN⟩ : ∃ N, p ^ n = N + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (pow_pos hp.pos _)).symm⟩
  have h0 : 0 < N := by have := Nat.one_lt_pow n0.ne' hp.one_lt; omega
  have : NeZero (N : Fl p) := ⟨fun e => by
    have := congrArg (Nat.cast (R := Fl p)) hN
    simp [e, n0.ne'] at this⟩
  obtain ⟨ζ, hζ⟩ := fl1.root (cyclotomic N (Fl p)) (cyclotomic.monic _ _)
    (by rw [natDegree_cyclotomic]; exact Nat.totient_pos.2 h0)
  rw [isRoot_cyclotomic_iff] at hζ
  exact ⟨N, ζ, hN.symm, h0, hζ, ⟨n, n0, by rw [hN, pow_succ, hζ.pow_eq_one, one_mul]⟩⟩
theorem frob_iter {Fr : Γ p} {z : Fl p} (h : σF Fr z = z ^ p) (e : ℕ) : σF (Fr ^ e) z = z ^ p ^ e := by
  induction e with
  | zero => simp [σF_one]
  | succ e ih => rw [pow_succ, σF_mul, h, map_pow, ih, ← pow_mul, pow_succ]
theorem deg_ex {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) (hI : ∀ g, Deg g 0 0 → g ∈ H) :
    ∃ (f : ℕ) (_ : NeZero f) (d : Γ p → ZMod f) (z : Fl p), (∀ a b, d (a * b) = d a + d b) ∧
      Function.Surjective d ∧ (∀ g, g ∈ H ↔ d g = 0) ∧ IsPrimitiveRoot z (p ^ f - 1) ∧ IsFrobeniusPeriodic z ∧
      ∀ g, σF g z = z ^ p ^ (d g).val := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨Q, ζ, Q0, ⟨n, n0, hn⟩, hζ, hZ⟩ := ex_zeta ho (fun g hg => hI g hg)
  obtain ⟨N, y, hN, N0, hy, hb⟩ := ex_root (p := p) n0
  have ζN : ζ ^ N = 1 := mul_right_cancel₀ (hζ.ne_zero Q0.ne') (by rw [← pow_succ, hN, hn, one_mul])
  obtain ⟨j, -, hj⟩ := (have : NeZero N := ⟨N0.ne'⟩; hy.eq_pow_of_pow_eq_one ζN)
  have S : ∀ g, σF g y = y → g ∈ H := fun g h => hZ g (by rw [← hj, map_pow, h])
  obtain ⟨ω, F, G, pω, hFG, hF, hg, hc, hr⟩ := core N0 hy hb
  obtain ⟨Fr, hFr⟩ := hc (ω ^ p) (hr p (by
    have : tm (y ^ p) = φA (tm y) := (frobenius_teichmuller_ainf₂ y).symm
    rw [this, aeval_algHom_apply, hF, map_zero]))
  have hFr' : σF Fr y = y ^ p := (hg Fr p).2 hFr
  have it := frob_iter hFr'
  have yp : y ^ p ^ n = y := by rw [← hN, pow_succ, hy.pow_eq_one, one_mul]
  have ex : ∃ e, 0 < e ∧ Fr ^ e ∈ H := ⟨n, n0, S _ (by rw [it, yp])⟩
  obtain ⟨f, hf⟩ : ∃ f, f = Nat.find ex := ⟨_, rfl⟩
  have f0 : 0 < f := hf ▸ (Nat.find_spec ex).1
  have fH : Fr ^ f ∈ H := hf ▸ (Nat.find_spec ex).2
  have : NeZero f := ⟨f0.ne'⟩
  have dv : ∀ e, Fr ^ e ∈ H ↔ f ∣ e := fun e => ⟨fun h => by
    have e1 : Fr ^ (e % f) ∈ H := by
      have : Fr ^ e = (Fr ^ f) ^ (e / f) * Fr ^ (e % f) := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      rw [this] at h
      exact (Subgroup.mul_mem_cancel_left _ (H.pow_mem fH _)).1 h
    by_contra hd
    have r0 : 0 < e % f := Nat.pos_of_ne_zero fun e0 => hd (Nat.dvd_of_mod_eq_zero e0)
    exact Nat.find_min ex (hf ▸ Nat.mod_lt e f0) ⟨r0, e1⟩, fun ⟨k, hk⟩ => by
      rw [hk, pow_mul]; exact H.pow_mem fH k⟩
  have E' : ∀ x y' : ℕ, x ≤ y' → y ^ p ^ x = y ^ p ^ y' → (x : ZMod f) = y' := fun x y' h e => by
    have : σF (Fr ^ (y' - x)) y = y := σF_injective (Fr ^ x) (by
      rw [← σF_mul, ← pow_add, Nat.add_sub_cancel' h, it, it, e])
    obtain ⟨k, hk⟩ := (dv _).1 (S _ this)
    rw [show y' = x + f * k by omega]
    simp
  have E : ∀ x y' : ℕ, y ^ p ^ x = y ^ p ^ y' → (x : ZMod f) = y' := fun x y' e => by
    rcases le_total x y' with h | h
    · exact E' x y' h e
    · exact (E' y' x h e.symm).symm
  choose e he using fun g : Γ p => frob_pow n0 yp g
  have sameH : ∀ g, g ∈ H ↔ Fr ^ e g ∈ H := fun g => by
    have : (Fr ^ e g)⁻¹ * g ∈ H := S _ (σF_injective (Fr ^ e g) (by
      rw [← σF_mul, mul_inv_cancel_left, he, it]))
    constructor
    · exact fun h => by simpa using H.mul_mem h (H.inv_mem this)
    · exact fun h => by simpa using H.mul_mem h this
  have fn : f ∣ n := (dv n).1 (S _ (by rw [it, yp]))
  have q1 : 0 < p ^ f - 1 := by have := Nat.one_lt_pow f0.ne' hp.one_lt; omega
  obtain ⟨m, hm⟩ : p ^ f - 1 ∣ N := by
    obtain ⟨k, rfl⟩ := fn
    have h1 : p ^ f - 1 + 1 = p ^ f := by omega
    have h2 : 1 ≡ (p ^ f) ^ k [MOD p ^ f - 1] := by
      have := ((show p ^ f - 1 + 1 ≡ 1 [MOD p ^ f - 1] by simp [Nat.ModEq]).pow k).symm
      rwa [h1, one_pow] at this
    have d := (Nat.modEq_iff_dvd' (Nat.pow_pos (Nat.pow_pos hp.pos))).1 h2
    rwa [← pow_mul, show p ^ (f * k) - 1 = N by omega] at d
  have pz : IsPrimitiveRoot (y ^ m) (p ^ f - 1) := hy.pow N0 (by rw [hm, mul_comm])
  have zq : (y ^ m) ^ p ^ f = y ^ m := by
    have : p ^ f = p ^ f - 1 + 1 := by omega
    conv_lhs => rw [this, pow_succ, pz.pow_eq_one, one_mul]
  refine ⟨f, ‹_›, fun g => (e g : ZMod f), y ^ m, fun a b => ?_, fun a => ?_, fun g => ?_, pz, ?_, fun g => ?_⟩
  · rw [← Nat.cast_add]
    exact E _ _ (by rw [← he, σF_mul, he, map_pow, he, ← pow_mul, ← pow_add])
  · refine ⟨Fr ^ a.val, ?_⟩
    have := E (e (Fr ^ a.val)) a.val (by rw [← he, it])
    simpa using this
  · rw [sameH, dv, ZMod.natCast_eq_zero_iff]
  · exact ⟨f, f0, zq⟩
  · rw [map_pow, he, ← pow_mul, mul_comm, pow_mul]
    exact pow_pow_eq_of_natCast_eq zq (by simp)
theorem exists_frobeniusDegree_ker_eq {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) (hI : ∀ g, Deg g 0 0 → g ∈ H) :
    ∃ (f : ℕ) (_ : NeZero f) (d : Γ p → ZMod f) (E : PadicCoeffField p) (ε : ZMod f → AinfWithCoefficients p (OE E)), FiniteDimensional ℚ_[p] E ∧
      Per d ε ∧ Function.Surjective d ∧ ∀ g, g ∈ H ↔ d g = 0 := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨f, _, d, z, hadd, hs, hk, pz, hb, hσ⟩ := deg_ex ho hI
  have f0 : 0 < f := Nat.pos_of_ne_zero (NeZero.ne f)
  have q1 : 1 < p ^ f := Nat.one_lt_pow f0.ne' hp.one_lt
  obtain ⟨n, hn⟩ : ∃ n, n = p ^ f - 1 := ⟨_, rfl⟩
  rw [← hn] at pz
  have hq : n + 1 = p ^ f := by omega
  have n0 : 0 < n := by omega
  obtain ⟨ω, F, G, pω, hFG, hF, hg, hc, -⟩ := core n0 pz hb
  have hI' : IsIntegral ℚ_[p] ω := IsIntegral.of_pow n0 (by rw [pω.pow_eq_one]; exact isIntegral_one)
  obtain ⟨E, hE⟩ : ∃ E : PadicCoeffField p, E = IntermediateField.adjoin ℚ_[p] {ω} := ⟨_, rfl⟩
  have fd : FiniteDimensional ℚ_[p] E := hE ▸ IntermediateField.adjoin.finiteDimensional hI'
  have nω : ‖ω‖ ≤ 1 := by
    have : ‖ω‖ ^ n = 1 := by rw [← norm_pow, pω.pow_eq_one, norm_one]
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) n0.ne').1 this).le
  obtain ⟨w, hw⟩ : ∃ w : OE E, (w : Qp p) = ω :=
    ⟨⟨ω, hE ▸ IntermediateField.mem_adjoin_simple_self _ _, nω⟩, rfl⟩
  have inj : Function.Injective (OE E).val := Subtype.val_injective
  have pw : IsPrimitiveRoot w n := (show IsPrimitiveRoot ((OE E).val w) n from (show (OE E).val w = ω from hw) ▸ pω).of_map_of_injective inj
  obtain ⟨ε, hε⟩ := per_of (A := OE E) hq n0 hadd pw (by rw [pz.pow_eq_one]) hσ hFG hF fun i e => by
    have e' : aeval (ω ^ i) F = 0 := by
      have := congrArg (OE E).val e
      rwa [← aeval_algHom_apply, map_zero, map_pow, show (OE E).val w = ω from hw] at this
    obtain ⟨g, hg'⟩ := hc _ e'
    exact ⟨(d g).val, Subtype.ext (by
      simp only [SubmonoidClass.coe_pow, hw]
      rw [← hg', (hg g _).1 (hσ g)])⟩
  exact ⟨f, ‹_›, d, E, ε, fd, hε, hs, hk⟩
end TotallyRealModularity.FontaineLaffaille.e
namespace TotallyRealModularity.FontaineLaffaille
theorem eps (p : ℕ) [Fact p.Prime] : UnramifiedPeriods p :=
  ⟨fun _ ho hI => e.exists_frobeniusDegree_ker_eq ho hI, fun _ _ _ _ _ _ _ _ x _ _ h => e.per_map x h⟩
end TotallyRealModularity.FontaineLaffaille
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.i
variable {p : ℕ} [Fact p.Prime] {f n N : ℕ} [NeZero f]
abbrev InducedIndex (f n : ℕ) [NeZero f] := ZMod f × Fin n
structure Sec (H : Subgroup (Γ p)) (d : Γ p → ZMod f) (s : ZMod f → Γ p) : Prop where
  add : ∀ a b, d (a * b) = d a + d b
  ker : ∀ g, g ∈ H ↔ d g = 0
  sec : ∀ a, d (s a) = a
  one : s 0 = 1
variable {H : Subgroup (Γ p)} {d : Γ p → ZMod f} {s : ZMod f → Γ p}
theorem Sec.d1 (hS : Sec H d s) : d 1 = 0 := by
  have := hS.add 1 1
  rw [mul_one] at this
  exact left_eq_add.1 this
theorem Sec.dinv (hS : Sec H d s) (g : Γ p) : d g⁻¹ = - d g := by
  have := hS.add g⁻¹ g
  rw [inv_mul_cancel, hS.d1] at this
  exact eq_neg_of_add_eq_zero_left this.symm
theorem Sec.mem (hS : Sec H d s) {a c : ZMod f} {g : Γ p} (h : a = c + d g) : (s a)⁻¹ * g * s c ∈ H := by
  rw [hS.ker, hS.add, hS.add, hS.dinv, hS.sec, hS.sec, h]; ring
section
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A] {σ : Γ p → GL (Fin n) A}
abbrev eB (ε : ZMod f → AinfWithCoefficients p A) (a : ZMod f) : BmaxPlusWithCoefficients p A := rB p A (ε a)
def Qb (s : ZMod f → Γ p) (ε : ZMod f → AinfWithCoefficients p A) (h : ℕ) (Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) :
    Matrix (InducedIndex f n) (InducedIndex f n) (BmaxPlusWithCoefficients p A) :=
  fun y x => eB ε (y.1 + x.1) * (BreuilKisin.gB A (s x.1) (PadicHodge.W.zB p A (PadicHodge.chi (s x.1)⁻¹) ^ h) * BreuilKisin.gB A (s x.1) (Q y.2 x.2))
end
end TotallyRealModularity.FontaineLaffaille.i
end
end
