import ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.ImplicationsFamilyFibres
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Functoriality.SmallRank.PadicHodgeTheory.AinfModules.RamifiedTowerTraces
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.FrobeniusDegreeKernel
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open ArtinSoluble.P PadicHodge PadicHodge.W PadicHodge.G Filter Topology TotallyRealModularity.FontaineLaffaille.e ArtinGalois.DeRhamFamilies
open scoped TensorProduct
namespace ArtinGaloisProofs.WeightLogAdditivity
noncomputable section
variable {p : ℕ} [Fact p.Prime]

structure RootOfUnityInTilt (p : ℕ) [Fact p.Prime] (f : ℕ) where
  N : ℕ
  hN : N + 1 = p ^ f
  N0 : 0 < N
  y : Fl p
  hy : IsPrimitiveRoot y N
  hb : IsFrobeniusPeriodic y
  ω : Qp p
  hω : (ω : ℂ_[p]) = (y.untilt : ℂ_[p])

theorem nonempty_rootOfUnityInTilt {f : ℕ} (f0 : 0 < f) : Nonempty (RootOfUnityInTilt p f) := by
  obtain ⟨N, y, hN, N0, hy, hb⟩ := ex_root (p := p) f0
  obtain ⟨ω, hω⟩ := exists_padicAlgClosure_coe_eq_of_isIntegral (a := (y.untilt : ℂ_[p])) (IsIntegral.of_pow N0 (by
    rw [← SubmonoidClass.coe_pow, ← map_pow, hy.pow_eq_one, map_one]; exact isIntegral_one))
  exact ⟨⟨N, hN, N0, y, hy, hb, ω, hω⟩⟩

variable {f : ℕ} (R : RootOfUnityInTilt p f)

theorem RootOfUnityInTilt.pow (i : ℕ) : ((R.ω ^ i : Qp p) : ℂ_[p]) = (R.y ^ i).untilt := by
  rw [PadicComplex.coe_eq, map_pow, ← PadicComplex.coe_eq, R.hω, map_pow]; rfl

theorem RootOfUnityInTilt.inj (i j : ℕ) : R.ω ^ i = R.ω ^ j ↔ R.y ^ i = R.y ^ j := by
  have fb : ∀ i, IsFrobeniusPeriodic (R.y ^ i) := fun i => by
    obtain ⟨n, h1, h2⟩ := R.hb; exact ⟨n, h1, by rw [← pow_mul, mul_comm, pow_mul, h2]⟩
  exact ⟨fun h => IsFrobeniusPeriodic.eq (fb i) (fb j) ((tiltNorm_sub_lt_one_iff_untilt _ _).2 (by rw [← R.pow, ← R.pow, h]; simp)),
    fun h => coe_inj (by rw [R.pow, R.pow, h])⟩

theorem RootOfUnityInTilt.prim : IsPrimitiveRoot R.ω R.N :=
  ⟨by simpa [R.hy.pow_eq_one] using (R.inj R.N 0).2,
    fun l hl => R.hy.dvd_of_pow_eq_one l (by simpa [hl] using (R.inj l 0).1)⟩

theorem RootOfUnityInTilt.gal (g : Γ p) {e : ℕ} (h : σF g R.y = R.y ^ e) : g R.ω = R.ω ^ e := coe_inj (by
  rw [R.pow, ← h, untilt_σF, ← σC_coe, R.hω]; rfl)

theorem RootOfUnityInTilt.y_pow : R.y ^ p ^ f = R.y := by rw [← R.hN, pow_succ, R.hy.pow_eq_one, one_mul]
theorem RootOfUnityInTilt.ω_pow : R.ω ^ p ^ f = R.ω := by rw [← R.hN, pow_succ, R.prim.pow_eq_one, one_mul]

theorem RootOfUnityInTilt.mod (a b : ℕ) (h : a ≡ b [MOD f]) : R.ω ^ p ^ a = R.ω ^ p ^ b := by
  have it : ∀ m, R.ω ^ p ^ (f * m) = R.ω := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, R.ω_pow]
  have : ∀ a, R.ω ^ p ^ a = R.ω ^ p ^ (a % f) := fun a => by
    conv_lhs => rw [← Nat.div_add_mod a f, pow_add, pow_mul, it]
  rw [this a, this b, show a % f = b % f from h]

theorem RootOfUnityInTilt.mod' (f0 : 0 < f) (a : ℕ) : R.ω ^ p ^ a = R.ω ↔ a ≡ 0 [MOD f] := by
  refine ⟨fun h => ?_, fun h => by rw [R.mod a 0 h]; simp⟩
  have hlt := Nat.mod_lt a f0
  by_contra hc
  have h1 : R.ω ^ p ^ (a % f) = R.ω := by rw [← R.mod a (a % f) (Nat.mod_modEq a f).symm, h]
  have hp := (Fact.out : p.Prime)
  have h2 : 1 < p ^ (a % f) := Nat.one_lt_pow hc hp.one_lt
  have h3 : p ^ (a % f) < p ^ f := Nat.pow_lt_pow_right hp.one_lt hlt
  have h4 : R.ω ^ (p ^ (a % f) - 1) = 1 :=
    mul_right_cancel₀ (R.prim.ne_zero R.N0.ne') (by rw [← pow_succ, Nat.sub_add_cancel h2.le, h1, one_mul])
  have h5 := Nat.le_of_dvd (by omega) (R.prim.dvd_of_pow_eq_one _ h4)
  have := R.hN
  omega

theorem ex_deg (f0 : 0 < f) : ∃ d : Γ p → ZMod f, (∀ a b, d (a * b) = d a + d b) ∧ Function.Surjective d ∧
    (∀ g, g R.ω = R.ω ^ p ^ (d g).val) := by
  have : NeZero f := ⟨f0.ne'⟩
  choose e he using fun g => frob_pow f0 R.y_pow g
  have hd : ∀ g, g R.ω = R.ω ^ p ^ ((e g : ZMod f)).val := fun g => by
    rw [R.gal g (he g), R.mod (e g) (e g : ZMod f).val (by rw [ZMod.val_natCast]; exact (Nat.mod_modEq _ _).symm)]
  have un : ∀ (g : Γ p) (a : ZMod f), g R.ω = R.ω ^ p ^ a.val → (e g : ZMod f) = a := fun g a h => by
    have h0 := hd g
    rw [h] at h0
    have key : R.ω ^ p ^ (a.val + (f - ((e g : ZMod f)).val)) = R.ω := by
      rw [pow_add, pow_mul, h0, ← pow_mul, ← pow_add, Nat.add_sub_cancel' (ZMod.val_lt _).le, R.ω_pow]
    have k1 := (ZMod.natCast_eq_natCast_iff _ _ _).2 ((R.mod' f0 _).1 key)
    rw [Nat.cast_add, Nat.cast_sub (ZMod.val_lt _).le, ZMod.natCast_self, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, Nat.cast_zero] at k1
    linear_combination -k1
  refine ⟨fun g => e g, fun a b => un _ _ ?_, fun a => ?_, hd⟩
  · rw [show (a * b) R.ω = a (b R.ω) from rfl, hd b, map_pow, hd a, ← pow_mul, ← pow_add]
    exact R.mod _ _ (by rw [ZMod.val_add]; exact (Nat.mod_modEq _ _).symm)
  · obtain ⟨w, F, G, pw, hFG, hF, hg, hc, hr⟩ := core R.N0 R.hy R.hb
    obtain ⟨Fr, hFr⟩ := hc (w ^ p) (hr p (by
      have : tm (R.y ^ p) = φA (tm R.y) := (frobenius_teichmuller_ainf₂ R.y).symm
      rw [this, Polynomial.aeval_algHom_apply, hF, map_zero]))
    exact ⟨Fr ^ a.val, un _ a (R.gal _ (frob_iter ((hg Fr p).2 hFr) _))⟩

theorem dD_aD_tm_root_pow (j : ℕ) : dD p (aD p (tm (R.y ^ j))) = fZ p (R.ω ^ j) := by
  have : NeZero R.N := ⟨R.N0.ne'⟩
  have hp : IsPrimitiveRoot (fD p R.ω) R.N := R.prim.map_of_injective (fD p).injective
  have h1 : (aD p (tm (R.y ^ j))) ^ R.N = 1 := by
    rw [← map_pow, ← tiltTeichmuller_pow, ← pow_mul, mul_comm, pow_mul, R.hy.pow_eq_one, one_pow]
    exact (congrArg (aD p) (map_one (WittVector.teichmuller p))).trans (map_one _)
  obtain ⟨i, -, hi⟩ := hp.eq_pow_of_pow_eq_one h1
  have h2 := congrArg (thD p) hi
  rw [← map_pow, thetaBdR_algClosureToBdRPlus, thetaBdR_ainfToBdRPlus, theta_teichmuller_eq_untilt₂, ← R.pow j] at h2
  change dD p (aD p (tm (R.y ^ j))) = dD p (fD p (R.ω ^ j))
  rw [← hi, ← map_pow, coe_inj h2]

theorem roots_set : {z : Qp p × Fl p | z.2 ^ (p ^ f - 1) = 1 ∧ (z.2.untilt : ℂ_[p]) = z.1}
    = (fun j => (R.ω ^ j, R.y ^ j)) '' (Finset.range R.N : Set ℕ) := by
  have : NeZero R.N := ⟨R.N0.ne'⟩
  have e : p ^ f - 1 = R.N := by have := R.hN; omega
  ext ⟨a, x⟩
  simp only [Set.mem_ofPred_eq, e, Set.mem_image, Finset.coe_range, Set.mem_Iio, Prod.mk.injEq]
  refine ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := R.hy.eq_pow_of_pow_eq_one h1
    exact ⟨i, hi, coe_inj (by rw [R.pow, h2]), rfl⟩
  · rintro ⟨j, -, rfl, rfl⟩
    exact ⟨by rw [← pow_mul, mul_comm, pow_mul, R.hy.pow_eq_one, one_pow], (R.pow j).symm⟩

end
end ArtinGaloisProofs.WeightLogAdditivity
