import Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import ArtinConjecture.GaloisFields.ClassFieldTheory.GrunwaldWang.Main
import ArtinConjecture.GaloisFields.ClassFieldTheory.NormCharacter.IdeleModels
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.TwistingCharacter
import Functoriality.SmallRank.GaloisRepresentations.RankOne.LiftingTheorems
-- Characters of prime order with a power that is not its own conjugate. Classical source: Grunwald-Wang (gln's `grunwaldWang_holds`).
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RankTwoByInduction
open NumberField IsDedekindDomain Filter AutomorphicRepresentationsGL ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.AutZ ArtinGaloisProofs.CharacterNormComposite
open scoped Classical
abbrev P (E : Type) [Field E] [NumberField E] := RamanujanSelberg.Pl E
abbrev A (E : Type) [Field E] [NumberField E] := RamanujanSelberg.Ad E
abbrev uf {E : Type} [Field E] [NumberField E] (v : P E) : (v.adicCompletion E)ˣ := SymplecticTransfer.unif v
variable {E : Type} [Field E] [NumberField E]

section loc
variable (w : P E)
def lg (x : (w.adicCompletion E)ˣ) : ℤ := WithZero.log (Valued.v x.1)
theorem lg_mul (x y) : lg w (x * y) = lg w x + lg w y := by
  simp only [lg, Units.val_mul, map_mul]; exact WithZero.log_mul (by simp) (by simp)
theorem norm_lg (x : (w.adicCompletion E)ˣ) : ‖x.1‖ = SymplecticTransfer.qv w ^ lg w x :=
  SymplecticTransfer.norm_of_val w (by rw [lg, WithZero.exp_log (by simp)])
theorem one_lt : (1 : ℝ) < SymplecticTransfer.qv w := by
  have h0 := mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot
  have h1 := mt Ideal.absNorm_eq_one_iff.1 w.isPrime.ne_top
  show (1 : ℝ) < ((Ideal.absNorm w.asIdeal : ℕ) : ℝ)
  exact_mod_cast (show 1 < Ideal.absNorm w.asIdeal by omega)
theorem lg_of_norm {x : (w.adicCompletion E)ˣ} {k : ℤ} (h : ‖x.1‖ = SymplecticTransfer.qv w ^ k) : lg w x = k :=
  zpow_right_injective₀ (one_pos.trans (one_lt w)) (one_lt w).ne' ((norm_lg w x).symm.trans h)
def ur (z : Circle) : (w.adicCompletion E)ˣ →* Circle where
  toFun x := z ^ lg w x
  map_one' := by simp [lg]
  map_mul' x y := by rw [lg_mul, zpow_add]
theorem continuous_ur (z : Circle) : Continuous (ur w z) := by
  refine continuous_of_continuousAt_one _ ((continuousAt_const (y := (1 : Circle))).congr ?_)
  have := Units.continuous_val.continuousAt.preimage_mem_nhds (Valued.locally_const (R := w.adicCompletion E) (x := ((1 : (w.adicCompletion E)ˣ) : w.adicCompletion E)) (by simp))
  filter_upwards [this] with x hx
  have hx : Valued.v x.1 = 1 := by simpa using hx
  simp [ur, lg, hx]
end loc

/-- The Hecke character of gln's other idele model. -/
def toH (χ : (A E)ˣ →* Circle) (h : IsUnitaryHeckeCharacter₇ χ) : Hecke E :=
  ⟨(Circle.toUnits.comp χ).comp (ofI E), Units.continuous_iff.2 ⟨continuous_subtype_val.comp (h.1.comp continuous_ofIdeleModel),
    continuous_subtype_val.comp ((h.1.comp continuous_ofIdeleModel).inv)⟩, fun a => by
    rw [← toIdeleModel_algebraMap, MonoidHom.comp_apply, MonoidHom.comp_apply, ofIdeleModel_toIdeleModel]; exact (congrArg Circle.toUnits (h.2 a)).trans (map_one _)⟩
theorem toH_loc (χ : (A E)ˣ →* Circle) (h) (v : P E) (x) : (toH χ h).χ (localIdeleEmbedding₂ v x) = Circle.toUnits (χ (locId v x)) := by
  exact congrArg (fun y => Circle.toUnits (χ y)) ((congrArg (ofI E) (toIdeleModel_localIdele v x)).symm.trans (ofIdeleModel_toIdeleModel _))

/-- As gln's `hecke_cjI_unif_eq_loc`, which asks for a CM field it does not need. -/
theorem conj_unif (χ : Hecke E) (σ : E ≃+* E) {v w : P E} (h : v = plE σ w) (u : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (χ.loc w)) :
    χ.χ (cjI σ (localIdeleEmbedding₂ v (SymplecticTransfer.unif v))) = χ.loc w (SymplecticTransfer.unif w) := by
  subst h
  rw [NonSolubleDescent.SatakeConjugation.conjIdele_localEmbedding₂, ← χ.loc_apply, u.val (k := 1), zpow_one]
  rw [Over.residue_card_eq_of_over (over_placeTransport σ w), zpow_neg_one]
  exact (norm_completionTransportEquiv w _).trans (SymplecticTransfer.norm_unif _)

/-- For a place `w` that `σ` moves: a character of prime order, trivial at any `w₀ ≠ w`, whose `n`-th power is not its own conjugate almost everywhere. -/
theorem exists_moved {n : ℕ} (n0 : 0 < n) (σ : E ≃+* E) {w w₀ : P E} (ne : plE σ w ≠ w) (n₀ : w₀ ≠ w) : ∃ χ : (A E)ˣ →* Circle, IsUnitaryHeckeCharacter₇ χ ∧
    (∀ x, χ (locId w₀ x) = 1) ∧ ¬ ∀ᶠ v : P E in cofinite, χ (locId (plE σ v) (uf _)) ^ n = χ (locId v (uf v)) ^ n := by
  obtain ⟨p, np, hp⟩ := Nat.exists_infinite_primes (n + 1)
  let z : Circle := Circle.exp (2 * Real.pi / p)
  have hz : (z : ℂ) = Complex.exp (2 * Real.pi * Complex.I / p) := by simp only [z, Circle.coe_exp]; congr 1; push_cast; ring
  have prim := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have zp : z ^ p = 1 := Circle.ext (by rw [Circle.coe_pow, hz, prim.pow_eq_one]; rfl)
  let S : Finset (P E) := {w, plE σ w, w₀}
  have mulB {a b : (A E)ˣ} (ha : a ∈ IdelesSupportedOn S) (hb : b ∈ IdelesSupportedOn S) : a * b ∈ IdelesSupportedOn S := fun v hv =>
    (show (a * b).val.2 v = a.val.2 v * b.val.2 v from rfl).trans (by rw [ha v hv, hb v hv, mul_one])
  have invB {a : (A E)ˣ} (ha : a ∈ IdelesSupportedOn S) : a⁻¹ ∈ IdelesSupportedOn S := fun v hv => by
    have h : a⁻¹.val.2 v * a.val.2 v = 1 := congrArg (fun t : A E => t.2 v) a.inv_mul
    rwa [ha v hv, mul_one] at h
  let B : Subgroup (A E)ˣ := ⟨⟨⟨IdelesSupportedOn S, mulB⟩, fun v _ => rfl⟩, invB⟩
  let e (v : P E) : (A E)ˣ →* (v.adicCompletion E)ˣ := Units.map { toFun := fun y => y.2 v, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have ce (v) : Continuous (e v) := Continuous.units_map _ ((RestrictedProduct.continuous_eval v).comp continuous_snd)
  have inB (v) (hv : v ∈ S) (x) : locId v x ∈ B := fun u hu => by
    have h := congrArg (fun t : IdeleGroup₃ E => ev u t.2.val) (toIdeleModel_localIdele v x)
    exact h.trans (ev_update_ne (show u ≠ v from fun h => hu (h ▸ hv)) ..)
  have es (v x) : e v (locId v x) = x := Units.ext (by
    have h := congrArg (fun t : IdeleGroup₃ E => ev v t.2.val) (toIdeleModel_localIdele v x)
    exact h.trans (ev_update_self ..))
  have en {u v} (h : u ≠ v) (x) : e u (locId v x) = 1 := Units.ext (by
    have h' := congrArg (fun t : IdeleGroup₃ E => ev u t.2.val) (toIdeleModel_localIdele v x)
    exact h'.trans (ev_update_ne h ..))
  have urp (t) : ur w z t ^ p = 1 := by
    show (z ^ lg w t) ^ p = 1
    rw [← zpow_natCast, zpow_comm, zpow_natCast, zp, one_zpow]
  obtain ⟨χ, hχ, -, ext⟩ := ArtinGalois.LocalGlobalCompatibilityInputs.grunwaldWang_holds E p S B (((ur w z).comp (e w)).comp B.subtype) hp rfl
    ((continuous_ur w z).comp ((ce w).comp continuous_subtype_val)) fun y => urp _
  have atw (x) : χ (locId w x) = ur w z x := (ext ⟨_, inB w (by simp [S]) x⟩).trans (congrArg (ur w z) (es w x))
  have off {v} (hv : v ∈ S) (h : v ≠ w) (x) : χ (locId v x) = 1 := (ext ⟨_, inB v hv x⟩).trans ((congrArg (ur w z) (en h.symm x)).trans (map_one _))
  refine ⟨χ, hχ, off (by simp [S]) n₀, fun inv => ?_⟩
  let H := toH χ hχ
  let K := PotentialAutomorphyCyclicTowers.hcj H σ
  let κ : Hecke E := ⟨(H.χ / K.χ) ^ n, (H.cont.div' K.cont).pow n, fun a => by simp [H.triv, K.triv]⟩
  have un := LocalCoefficients.BaseChangeRankOne.unr_ae H
  have triv : ∀ᶠ v in cofinite, ∀ b, κ.loc v b = 1 := by
    have back := (plE σ).symm.injective.tendsto_cofinite.eventually (inv.and un)
    filter_upwards [LocalCoefficients.BaseChangeRankOne.unr_ae κ, back] with v u ⟨i, u'⟩
    refine DFunLike.congr_fun (LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar.ext u (c' := 1) (fun _ _ => rfl) ?_)
    have k : K.χ (localIdeleEmbedding₂ v (SymplecticTransfer.unif v)) = _ := conj_unif H σ ((plE σ).apply_symm_apply v).symm u'
    rw [Hecke.loc_apply] at k ⊢
    rw [(plE σ).apply_symm_apply] at i
    show (H.χ _ / K.χ _) ^ n = 1
    have i' := congrArg Circle.toUnits i
    rw [map_pow, map_pow] at i'
    rw [k, toH_loc, toH_loc, div_pow, i', div_self']
  have all := LocalCoefficients.Lift.heckeChar_trivial_of_loc_trivial κ triv.toFinset (fun v hv => by simpa using hv) (localIdeleEmbedding₂ (plE σ w) (SymplecticTransfer.unif _))
  have uw : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (H.loc w) := fun x hx => by
    rw [Hecke.loc_apply, toH_loc, atw]
    have : lg w x = 0 := lg_of_norm w (by simpa using hx)
    simp [ur, this]
  have k : K.χ (localIdeleEmbedding₂ (plE σ w) (SymplecticTransfer.unif _)) = _ := conj_unif H σ rfl uw
  change (H.χ _ / K.χ _) ^ n = 1 at all
  have l : lg w (uf w) = -1 := lg_of_norm w (by rw [zpow_neg_one]; exact SymplecticTransfer.norm_unif w)
  rw [k, Hecke.loc_apply, toH_loc, toH_loc, off (by simp [S]) ne, atw, map_one, one_div, inv_pow, inv_eq_one] at all
  have a2 : ((ur w z (uf w) : Circle) : ℂ) ^ n = 1 := by simpa using congrArg Units.val all
  have all : (z ^ lg w (uf w)) ^ n = 1 := Circle.ext ((Circle.coe_pow (ur w z (uf w)) n).trans (a2.trans Circle.coe_one.symm))
  rw [l, zpow_neg_one, inv_pow, inv_eq_one] at all
  have := (prim.pow_eq_one_iff_dvd n).1 (by rw [← hz, ← Circle.coe_pow, all]; rfl)
  exact absurd (Nat.le_of_dvd n0 this) (by omega)

end RankTwoByInduction
namespace RankTwoByInduction
open NumberField IsDedekindDomain
variable {E : Type} [Field E] [NumberField E]

/-- If an automorphism of the integers fixes every prime ideal, it fixes every ideal. -/
theorem map_eq_of_primes (τ : 𝓞 E ≃+* 𝓞 E) (fix : ∀ v : HeightOneSpectrum (𝓞 E), v.asIdeal.map τ = v.asIdeal) (I : Ideal (𝓞 E)) : I.map τ = I := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact Ideal.map_bot
  | h₂ x hx => rw [Ideal.isUnit_iff.1 hx]; exact Ideal.map_top _
  | h₃ a p ha hp ih => rw [Ideal.map_mul, ih, fix ⟨p, Ideal.isPrime_of_prime hp, hp.ne_zero⟩]

theorem exists_moved_ideal (τ : 𝓞 E ≃+* 𝓞 E) (ne : τ ≠ RingEquiv.refl _) : ∃ v : HeightOneSpectrum (𝓞 E), v.asIdeal.map τ ≠ v.asIdeal := by
  by_contra! fix
  obtain ⟨θ, hθ⟩ : ∃ θ, τ θ ≠ θ := by by_contra! h; exact ne (RingEquiv.ext h)
  have d0 : Algebra.norm ℤ (τ θ - θ) ≠ 0 := Algebra.norm_ne_zero_iff.2 (sub_ne_zero.2 hθ)
  have dv (m : ℤ) : (m : 𝓞 E) - θ ∣ τ θ - θ := by
    have h := Ideal.mem_map_of_mem τ (Ideal.mem_span_singleton_self ((m : 𝓞 E) - θ))
    rw [map_eq_of_primes τ fix, Ideal.mem_span_singleton, map_sub, map_intCast] at h
    have := dvd_sub dvd_rfl h
    simpa using this
  have ev (m : ℤ) : (LinearMap.charpoly (Algebra.lmul ℤ (𝓞 E) θ)).eval m = Algebra.norm ℤ ((m : 𝓞 E) - θ) := by
    rw [LinearMap.eval_charpoly, Algebra.norm_apply]
    congr 1
    ext x : 1
    simp
  have fin : (Set.range fun m : ℤ => (LinearMap.charpoly (Algebra.lmul ℤ (𝓞 E) θ)).eval m).Finite :=
    (Set.finite_Icc (-|Algebra.norm ℤ (τ θ - θ)|) |Algebra.norm ℤ (τ θ - θ)|).subset (by
      rintro _ ⟨m, rfl⟩
      exact abs_le.1 (Int.le_of_dvd (abs_pos.2 d0) ((abs_dvd_abs _ _).2 (by simpa only [ev] using map_dvd (Algebra.norm ℤ) (dv m)))))
  refine Set.infinite_univ ((fin.preimage' fun c _ => ?_).subset fun m _ => Set.mem_range_self m)
  by_contra hc
  have e := Polynomial.eq_of_infinite_eval_eq _ (Polynomial.C c) (Set.Infinite.mono (fun m h => by simpa using h) hc)
  have g := LinearMap.charpoly_natDegree (Algebra.lmul ℤ (𝓞 E) θ)
  have z := congrArg Polynomial.natDegree e
  rw [Polynomial.natDegree_C] at z
  exact (Module.finrank_pos (R := ℤ) (M := 𝓞 E)).ne' (g.symm.trans z)

open AutomorphicRepresentationsGL in
theorem exists_moved_place (σ : E ≃+* E) (ne : σ ≠ RingEquiv.refl _) : ∃ w : HeightOneSpectrum (𝓞 E), plE σ w ≠ w := by
  obtain ⟨w, hw⟩ := exists_moved_ideal (RingOfIntegers.mapRingEquiv σ) fun h => ne (RingEquiv.ext fun x => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) x
    have k (c : 𝓞 E) : σ (algebraMap (𝓞 E) E c) = algebraMap (𝓞 E) E c := congrArg (algebraMap (𝓞 E) E) (RingEquiv.congr_fun h c)
    simp [map_div₀, k])
  refine ⟨w, fun e => hw ?_⟩
  have e' := congrArg HeightOneSpectrum.asIdeal ((Equiv.symm_apply_eq _).1 e)
  exact (Ideal.comap_symm _).symm.trans e'.symm
end RankTwoByInduction

namespace RankTwoByInduction
open NumberField IsDedekindDomain Filter AutomorphicRepresentationsGL ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.AutZ ArtinGaloisProofs.CharacterNormComposite
/-- For every automorphism but the identity, and away from any given place, some unitary character has no power that is its own conjugate. -/
theorem exists_moved_char {E : Type} [Field E] [NumberField E] {n : ℕ} (n0 : 0 < n) (σ : E ≃+* E) (ne : σ ≠ RingEquiv.refl _) :
    ∃ w : P E, plE σ w ≠ w ∧ ∀ w₀ : P E, w₀ ≠ w → ∃ χ : (A E)ˣ →* Circle, IsUnitaryHeckeCharacter₇ χ ∧ (∀ x, χ (locId w₀ x) = 1) ∧
      ¬ ∀ᶠ v : P E in cofinite, χ (locId (plE σ v) (uf _)) ^ n = χ (locId v (uf v)) ^ n :=
  (exists_moved_place σ ne).imp fun _ h => ⟨h, fun _ k => exists_moved n0 σ h k⟩
end RankTwoByInduction
