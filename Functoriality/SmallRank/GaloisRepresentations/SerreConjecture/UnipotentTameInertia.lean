import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.Statement
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.ConjugationTransport
import Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.Adequacy
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation (eta kp integralCyclotomicChar Pol Lim Pt van V One Cls AreUniversalLocalLifts)
open PolarisedDeformation.mk1 (cs aM)
open TotallyRealModularity.SerreNebentypus (eQ IsTeichmullerCharacter)
open Matrix.GeneralLinearGroup (map)
open TotallyRealModularity.DecompositionGroupFamilies
noncomputable section
namespace TotallyRealModularity.H.j
open g
variable {l : ℕ} [Fact l.Prime]

lemma pow_sq {B : Type} [Ring B] {x : B} (h : x ^ 2 = 0) (n : ℕ) : (1 + x) ^ n = 1 + n • x := by
  have xx : x * x = 0 := by rwa [← sq]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, xx, smul_zero, add_zero, add_smul, one_smul]
    abel

lemma pow_l {A : Type} [CommRing A] (l0 : (l : A) = 0) {u : GL (Fin 2) A} (h : (u.val - 1) ^ 2 = 0) : u ^ l = 1 := Units.ext (by
  have e := pow_sq h l
  rw [add_sub_cancel] at e
  have : l • (u.val - 1) = 0 := by
    ext i j
    simp [nsmul_eq_mul, l0]
  rw [Units.val_pow_eq_pow_val, e, this, add_zero]; rfl)

variable {E : Cf l}

lemma kill {k : Fld} {P : Ideal Zb} {τ : G} {t : G → ℤ_[l]} (A : CompleteNoetherianLocalAlgebra E) (K : TotallyRealModularity.Kb.IsEquivariantInertiaCharacter k P t) (hτ : TameTaylorWilesSystems.GeneratesProLInertia l k P τ)
    (t1 : t τ = 1) {r : Rep 2 A.R} (l0 : (l : A.R) = 0) (hr : IsHom (Ine P ⊓ Gal k) r)
    (hc : Cont (Ine P ⊓ Gal k) (maximalIdeal A.R) r) (hs : ∀ g ∈ Ine P ⊓ Gal k, ((r g).val - 1) ^ 2 = 0) {g : G}
    (hg : g ∈ Ine P ⊓ Gal k) (hd : (l : ℤ_[l]) ∣ t g) : r g = 1 := by
  have z0 : PadicInt.toZMod (t g) = 0 := by
    obtain ⟨w, hw⟩ := hd
    rw [hw, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  have key : ∀ n, ∀ i j, ((r g).val - 1) i j ∈ maximalIdeal A.R ^ n := fun n i j => by
    let q : A.R →+* A.R ⧸ maximalIdeal A.R ^ n := Ideal.Quotient.mk _
    let f : G → Multiplicative (ZMod l) × GL (Fin 2) (A.R ⧸ maximalIdeal A.R ^ n) :=
      fun x => (.ofAdd (PadicInt.toZMod (t x)), map q (r x))
    have hom : IsHom (Ine P ⊓ Gal k) f := fun a x b y => by
      refine Prod.ext ?_ ?_
      · simp [f, K.add a x b y, ofAdd_add]
      · simp [f, hr a x b y]
    have sm : Sm (Ine P ⊓ Gal k) f := by
      obtain ⟨N₁, f₁, h₁⟩ := K.sm 1
      obtain ⟨U, hU, hU'⟩ := hc n
      obtain ⟨N₂, f₂, h₂⟩ := nhds_Gal hU
      refine ⟨N₁ ⊔ N₂, fd_sup f₁ f₂, fun x hx hN => ?_⟩
      have m := mem_Gal_sup.1 hN
      refine Prod.ext ?_ (push_one q fun i j => Ideal.Quotient.eq_zero_iff_mem.2 (hU' x (h₂ m.2) hx i j))
      obtain ⟨w, hw⟩ := h₁ x hx m.1
      have : PadicInt.toZMod (t x) = 0 := by
        rw [hw, pow_one, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
      simp [f, this]
    have tor : ∀ x ∈ Ine P ⊓ Gal k, ∃ b : ℕ, f x ^ l ^ b = 1 := fun x hx => ⟨1, by
      rw [pow_one]
      refine Prod.ext ?_ ?_
      · simp only [f, Prod.pow_fst, Prod.fst_one, ← ofAdd_nsmul]
        simp
      · simp only [f, Prod.pow_snd, Prod.snd_one, ← map_pow, pow_l l0 (hs x hx), map_one]⟩
    obtain ⟨a, ha⟩ := hτ.2 _ f hom sm tor g hg
    have h1 := congrArg Prod.fst ha
    have h2 := congrArg Prod.snd ha
    simp only [f, Prod.pow_fst, Prod.pow_snd, t1, z0, map_one] at h1 h2
    have h3 : ((a : ℤ) : ZMod l) = 0 := by
      rw [← ofAdd_zsmul] at h1
      simpa using Multiplicative.ofAdd.injective h1
    obtain ⟨c, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a l).1 h3
    have h4 : map q (r g) = 1 := by
      rw [← h2, zpow_mul, zpow_natCast, ← map_pow, pow_l l0 (hs τ hτ.1), map_one, one_zpow]
    have h5 : q ((r g).val i j) = (1 : Matrix (Fin 2) (Fin 2) _) i j := congrArg (fun u : GL (Fin 2) _ => u.val i j) h4
    refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
    rw [Matrix.sub_apply, map_sub, sub_eq_zero]
    change q _ = q _
    rw [h5]
    by_cases e : i = j <;> simp [Matrix.one_apply, e]
  refine Units.ext ?_
  ext i j
  have : ((r g).val - 1) i j = 0 := by
    have b := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A.R) (Ideal.IsPrime.ne_top inferInstance)
    exact (Ideal.mem_bot.1 (b ▸ Ideal.mem_iInf.2 fun n => key n i j))
  exact sub_eq_zero.1 this

end TotallyRealModularity.H.j
end
end
