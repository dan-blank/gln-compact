import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Defs
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.UnitClasses
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.FlatReductionShapes
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.LevelTwoDeterminant
import Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems
open EllipticTateModule (ez um md)
open TotallyRealModularity.G (EigenvalueRatioOrderGt repOverIntegralClosure)
noncomputable section
namespace TotallyRealModularity.CrystallineReductionInertia
variable {l : ℕ} [hl : Fact l.Prime]

theorem unip {M : GL (Fin 2) (ZMod l)} (t : M.val.trace = 2) (d : M.val.det = 1) : M ^ l = 1 := by
  have e : (M.val - 1) ^ 2 = 0 := by
    rw [trace_fin_two] at t
    rw [det_fin_two] at d
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination M.val 0 0 * t - d
    · linear_combination M.val 0 1 * t
    · linear_combination M.val 1 0 * t
    · linear_combination M.val 1 1 * t - d
  have := sub_pow_char_of_commute l (Commute.one_right M.val)
  rw [pow_eq_zero_of_le hl.out.two_le e, one_pow] at this
  exact Units.ext (by rw [Units.val_pow_eq_pow_val]; exact (sub_eq_zero.1 this.symm))

theorem grp {Γ K : Type} [Group Γ] [Field K] (i : ZMod l →+* K) (I : Subgroup Γ) (R : Γ → GL (Fin 2) (ZMod l)) (v : Γ → K)
    (hR : ∀ a ∈ I, ∀ b ∈ I, R (a * b) = R a * R b) (hv : ∀ a ∈ I, ∀ b ∈ I, v (a * b) = v a * v b) (v1 : v 1 = 1)
    {g : Γ} (hg : g ∈ I) (gen : ∀ x ∈ I, ∃ m : ℕ, v x = v g ^ m) {a b m₀ : ℕ}
    (tr : ∀ x ∈ I, i (R x).val.trace = v x ^ a + v x ^ b) (dt : ∀ x ∈ I, i (R x).val.det = v x ^ a * v x ^ b)
    (ne : ∀ m, 0 < m → m ≤ m₀ → v g ^ (m * a) ≠ v g ^ (m * b)) :
    EigenvalueRatioOrderGt m₀ (R g) ∧ (¬ l ∣ Nat.card (R '' (I : Set Γ)) → ∀ x ∈ I, ∃ m : ℕ, R x = R g ^ m) := by
  let r : I →* GL (Fin 2) (ZMod l) := MonoidHom.mk' (fun x => R x) fun a b => hR _ a.2 _ b.2
  let w : I →* K := ⟨⟨fun x => v x, v1⟩, fun a b => hv _ a.2 _ b.2⟩
  have rp : ∀ m : ℕ, R (g ^ m) = R g ^ m := fun m => map_pow r ⟨g, hg⟩ m
  have wp : ∀ m : ℕ, v (g ^ m) = v g ^ m := fun m => map_pow w ⟨g, hg⟩ m
  refine ⟨fun m m0 m1 e => ne m m0 m1 ?_, fun hc x hx => ?_⟩
  · have := congrArg i e
    rw [← rp, map_pow, map_mul, tr _ (I.pow_mem hg m), dt _ (I.pow_mem hg m), wp, map_ofNat] at this
    rw [pow_mul, pow_mul, ← sub_eq_zero]
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination this)
  · obtain ⟨m, hm⟩ := gen x hx
    refine ⟨m, ?_⟩
    set y : I := ⟨x, hx⟩ * (⟨g, hg⟩ ^ m)⁻¹ with hy
    have y1 : v y = 1 := by
      change w y = 1
      rw [hy, map_mul, show w ⟨x, hx⟩ = w (⟨g, hg⟩ ^ m) from hm.trans (wp m).symm, ← map_mul, mul_inv_cancel, map_one]
    have u : r y ^ l = 1 := unip (i.injective (by rw [map_ofNat]; erw [tr _ y.2, y1]; norm_num))
      (i.injective (by rw [map_one]; erw [dt _ y.2, y1]; norm_num))
    have c : r y ^ Nat.card (R '' (I : Set Γ)) = 1 := by
      have e : (r.range : Set _) = R '' (I : Set Γ) := Set.ext fun z =>
        ⟨fun ⟨x, e⟩ => ⟨x, x.2, e⟩, fun ⟨x, h, e⟩ => ⟨⟨x, h⟩, e⟩⟩
      rw [← e]
      exact congrArg Subtype.val (pow_card_eq_one' (G := r.range) (x := ⟨r y, y, rfl⟩))
    have o : r y = 1 := by
      have := pow_gcd_eq_one.2 ⟨u, c⟩
      rwa [(hl.out.coprime_iff_not_dvd.2 hc).gcd_eq_one, pow_one] at this
    rw [hy, map_mul, map_inv, map_pow, mul_inv_eq_one] at o
    exact o

theorem chK : CharP (kl l) l := (CharP.charP_iff_prime_eq_zero hl.out).2 (by
  rw [← map_natCast (residue (Ol l))]
  exact LocalLiftingRing.res_eq_zero.2 (by simpa using TotallyRealModularity.FontaineLaffaille.v.np1 (p := l)))

theorem residue_zO_eq_toZMod (i : ZMod l →+* kl l) (z : ℤ_[l]) : residue (Ol l) (EllipticTateModule.zO l z) = i (PadicInt.toZMod z) :=
  have := chK (l := l)
  DFunLike.congr_fun (LarsenPink.TameInertiaTriangularForm.padicInt_ringHom_ext_of_charP ((residue (Ol l)).comp (EllipticTateModule.zO l)) (i.comp PadicInt.toZMod)) z

theorem pow_ne_pow_of_isPrimitiveRoot {K : Type} [Field K] {x : K} {N s t : ℕ} (h : IsPrimitiveRoot x N) (s0 : s < t) (t0 : t < N) :
    x ^ s ≠ x ^ t := fun e => s0.ne (h.pow_inj (s0.trans t0) t0 e)

theorem cp2 {K : Type} [Field K] {M : Matrix (Fin 2) (Fin 2) K} {c : K}
    (h : M.charpoly = (Polynomial.X - 1) * (Polynomial.X - Polynomial.C c)) : M.trace = 1 + c ∧ M.det = 1 * c := by
  rw [charpoly_fin_two] at h
  have a := congrArg (Polynomial.eval 0) h
  have b := congrArg (Polynomial.eval 1) h
  simp at a b
  exact ⟨by linear_combination a - b, by rw [a, one_mul]⟩

variable {k : Fld} {P : Ideal Zb} {ρ : Rep 2 ℤ_[l]} {u m₀ : ℕ}
theorem ord (hP : P.IsMaximal) (hlP : (l : Zb) ∈ P) (u0 : 0 < u) (hC : m₀ * u + 1 < l) (hom : IsHom (Ine P) (md ρ))
    (h : ∀ g ∈ Ine P, (md ρ g).val.charpoly =
      (Polynomial.X - 1) * (Polynomial.X - Polynomial.C (((um l (ez l g))⁻¹ ^ u : (ZMod l)ˣ) : ZMod l))) :
    ∃ g ∈ Ine P, EigenvalueRatioOrderGt m₀ (md ρ g) ∧
      (¬ l ∣ Nat.card (md ρ '' (Ine P : Set G)) → ∀ x ∈ Ine P, ∃ m : ℕ, md ρ x = md ρ g ^ m) := by
  obtain ⟨c, hc⟩ := IsCyclic.exists_monoid_generator (α := (ZMod l)ˣ)
  have oc : orderOf c = l - 1 := by
    rw [orderOf_eq_card_of_forall_mem_powers hc, Nat.card_eq_fintype_card, ZMod.card_units]
  obtain ⟨z, hz⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := l)) (c⁻¹ : (ZMod l)ˣ)
  have zu : IsUnit z := by
    by_contra hn
    have : z ∈ RingHom.ker (PadicInt.toZMod (p := l)) := by rw [PadicInt.ker_toZMod]; exact hn
    exact (c⁻¹).ne_zero (hz ▸ this)
  obtain ⟨g, hg, e⟩ := EllipticTateModule.InertiaCyclotomicReciprocity.cyclotomic_surjective_on_inertia P hP hlP zu.unit
  have eg : (um l (ez l g))⁻¹ = c := by
    rw [inv_eq_iff_eq_inv, e]; exact Units.ext hz
  have em : ∀ a b, ez l (a * b) = ez l a * ez l b := fun a b => map_mul (cyclotomicCharacter Qb l) a.toRingEquiv b.toRingEquiv
  have e1 : ez l 1 = 1 := map_one (cyclotomicCharacter Qb l)
  refine ⟨g, hg, grp (RingHom.id _) (Ine P) (md ρ) (fun x => (((um l (ez l x))⁻¹ : (ZMod l)ˣ) : ZMod l)) hom
    (fun a _ b _ => by rw [em, map_mul, mul_inv, Units.val_mul]) (by simp [e1]) hg (a := 0) (b := u) (fun x _ => ?_)
    (fun x hx => ?_) (fun x hx => ?_) fun m m0 m1 => ?_⟩
  · obtain ⟨m, hm⟩ := hc (um l (ez l x))⁻¹
    exact ⟨m, by simp only [eg, ← hm, Units.val_pow_eq_pow_val]⟩
  · rw [pow_zero, ← Units.val_pow_eq_pow_val]; exact (cp2 (h x hx)).1
  · rw [pow_zero, ← Units.val_pow_eq_pow_val]; exact (cp2 (h x hx)).2
  · have p : IsPrimitiveRoot (c : ZMod l) (l - 1) := IsPrimitiveRoot.coe_units_iff.2 (oc ▸ IsPrimitiveRoot.orderOf c)
    simp only [eg]
    have := Nat.mul_le_mul_right u m1
    exact pow_ne_pow_of_isPrimitiveRoot p (by simpa using ⟨m0, u0⟩) (by omega)

end TotallyRealModularity.CrystallineReductionInertia
