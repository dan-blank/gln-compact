import Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.MonomialIrreducibility
import Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.HodgeTateWeights
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
open PolarisedDeformation

def IntAt (P : Ideal Zb) (x : Qb) : Prop := ∃ a b : Zb, b ∉ P ∧ x * (b : Qb) = (a : Qb)
def UnitAt (P : Ideal Zb) (x : Qb) : Prop := x ≠ 0 ∧ IntAt P x ∧ IntAt P x⁻¹

structure IsConjDualFiniteOrderChar {A : Type} [CommRing A] (K : Fld) (η : G → Aˣ) : Prop where
  hom : IsHom (Gal K) η
  sm : Sm (Gal K) η
  cd : ∀ s ∈ Gal (kp K), s ∉ Gal K → ∀ g ∈ Gal K, η (s * g * s⁻¹) * η g = 1

structure ResOut {n : ℕ} (N : ℕ) (L : Fld) (D : Set (Ideal Zb)) (p l : ℕ) [Fact p.Prime] [Fact l.Prime]
    (c : Qb) (Rp : Qb → Qb → Rep n (Ol p)) (Rl : Qb → Qb → Rep n (Ol l)) (ρb : Rep n (kl p))
    (Lp : Fld) (τ : Qb) (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ) : Prop where
  tr : TR Lp
  gal : GalOver (kp L) Lp
  mem : τ ∈ Lp
  splD : ∀ P ∈ D, loc (kp L) P ≤ Gal Lp
  splL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc (kp L) P ≤ Gal Lp
  good : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → IntAt P τ ∧ UnitAt P (τ ^ N - c)
  isoL : Iso (Gal (Lp ⊔ L)) (TensorProductLifting.tw (red (Rl c 0)) η') (red (Rl c τ))
  isoP : Iso (Gal (Lp ⊔ L)) (TensorProductLifting.tw ρb η) (red (Rp c τ))
  cdL : IsConjDualFiniteOrderChar (Lp ⊔ L) η'
  cdP : IsConjDualFiniteOrderChar (Lp ⊔ L) η
  trivL : ∀ P : Ideal Zb, P.IsMaximal → (P ∈ D ∨ (l : Zb) ∈ P) → ∀ g ∈ loc (Lp ⊔ L) P, η' g = 1
  unrP : ∀ P ∈ D, ∀ g ∈ Ine P ⊓ Gal (Lp ⊔ L), η g = 1

end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace T

def Cliff : Prop := ∀ (l n c : ℕ) [Fact l.Prime] (L M : Fld) (R₁ R₂ : Rep n (Ol l)), n.Prime → n ≠ 2 →
  GalOver (kp L) M → L ≤ M → (Gal M).relIndex (Gal L) = n →
  (∀ s ∈ Gal (kp L), ∀ g ∈ Gal L, s * g * s⁻¹ * g⁻¹ ∈ Gal M) → (∃ s ∈ Gal (kp L), s ∉ Gal L) →
  IsRep (Gal L) R₁ → IsRep (Gal L) R₂ → Irr (Gal L) (gen R₁) → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal L) (gen R₂) →
  IsPolarisedOnTraces₂ c (kp L) L (eps l) (gen R₁) → IsPolarisedOnTraces₂ c (kp L) L (eps l) (gen R₂) →
  (∀ g ∈ Gal M, (gen R₁ g).val.charpoly = (gen R₂ g).val.charpoly) →
  ∀ g ∈ Gal L, (gen R₁ g).val.charpoly = (gen R₂ g).val.charpoly

def Dg' (l m : ℕ) (K : Fld) (D : Set (Ideal Zb)) : Prop :=
  IsSplitPlaceSetAwayFromEll l K D ∧ Two D ∅ ∧ ∀ P ∈ D, GaloisComparison.qq K P ≡ 1 [MOD 4 * m]

def HsG : Prop := ∀ (l m k : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (πb : Cusp K (Fin m)) (ra rb : Rep m (Ol l)) (D : Set (Ideal Zb)), Pk m k → Dg' l m K D →
  (∀ P ∈ D, (k : Zb) ∉ P) → Fd K →
  IsRep (Gal K) ra → Pol (kp K) K (eps l) (gen ra) → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen ra) →
  (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → (l : Zb) ∉ P → Unram K P ra) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K P ∧ PadicHodge.D.cris m l K P ra ∧ PadicHodge.D.dR m l K P ra (hodgeTateArithProgression l m 1)) →
  (∀ P ∈ D, ∃ e, TyG ι K P ra e) →
  IsTypedIwahoriForm πb (m * k) l D ∅ → IsAttachedIntegerExponent πb ι (hf m) rb → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rb) → Iso (Gal K) (red ra) (red rb) →
  CyclotomicImageCondition (2 * (m * k)) K ra →
  ∃ (L : Fld) (_ : NumberField L) (A : Cusp L (Fin m)), FieldTower₃ K L ∧ (∀ P ∈ D, loc K P ≤ Gal L) ∧
    Rg A ∧ W0 A ∧ IsAttachedIntegerExponent A ι (hf m) ra ∧ (∀ P ∈ D, IsSupercuspidalAt₂ A P) ∧ ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph A P

end T
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.BrauerNesbittSubgroup
open AutomorphicRepresentationsGL.GaloisRepresentationBasics

variable {E : Type} [Field E] {n : ℕ} {S N : Subgroup G} {R₁ R₂ : Rep n E}

lemma ss_toH_of_complements (h : IsHom S R₁) (c : IsCompletelyReducibleOn S R₁) : IsSemisimpleMatrixRep (toH h) := fun U hU =>
  (c U fun g hg => hU ⟨g, hg⟩).imp fun _ w => ⟨fun g => w.1 g g.2, w.2⟩

lemma bn [CharZero E] (h₁ : IsHom S R₁) (h₂ : IsHom S R₂) (c₁ : IsCompletelyReducibleOn S R₁) (c₂ : IsCompletelyReducibleOn S R₂)
    (e : ∀ g ∈ S, (R₁ g).val.trace = (R₂ g).val.trace) :
    ∃ X : GL (Fin n) E, ∀ g ∈ S, X.val * (R₁ g).val = (R₂ g).val * X.val := by
  obtain ⟨X, hX⟩ := brauer_nesbitt_semisimple₂ (ss_toH_of_complements h₁ c₁) (ss_toH_of_complements h₂ c₂) (funext fun g => e g g.2)
  exact ⟨X, fun g hg => hX ⟨g, hg⟩⟩

def Tw (N : Subgroup G) (R₁ R₂ : Rep n E) : Submodule E (Matrix (Fin n) (Fin n) E) where
  carrier := {X | ∀ m ∈ N, X * (R₁ m).val = (R₂ m).val * X}
  add_mem' {a b} ha hb m hm := by rw [add_mul, mul_add, ha m hm, hb m hm]
  zero_mem' m _ := by simp
  smul_mem' c a ha m hm := by rw [Matrix.smul_mul, Matrix.mul_smul, ha m hm]

def cj (R₁ R₂ : Rep n E) (t : G) : Module.End E (Matrix (Fin n) (Fin n) E) where
  toFun X := (R₂ t).val * X * ((R₁ t)⁻¹).val
  map_add' a b := by rw [mul_add, add_mul]
  map_smul' c a := by simp

lemma tw_conj (h₁ : IsHom S R₁) (h₂ : IsHom S R₂) (hN : N ≤ S)
    (nm : ∀ g ∈ S, ∀ u ∈ N, g * u * g⁻¹ ∈ N) {t : G} (ht : t ∈ S) {X} (hX : X ∈ Tw N R₁ R₂) :
    cj R₁ R₂ t X ∈ Tw N R₁ R₂ := by
  intro m hm
  have hu : t⁻¹ * m * t ∈ N := by simpa using nm _ (inv_mem ht) m hm
  have e₁ : R₁ m * R₁ t = R₁ t * R₁ (t⁻¹ * m * t) := by
    rw [← h₁ _ (hN hm) _ ht, ← h₁ _ ht _ (hN hu)]; congr 1; group
  have e₂ : R₂ m * R₂ t = R₂ t * R₂ (t⁻¹ * m * t) := by
    rw [← h₂ _ (hN hm) _ ht, ← h₂ _ ht _ (hN hu)]; congr 1; group
  have e₁' : (R₁ t)⁻¹ * R₁ m = R₁ (t⁻¹ * m * t) * (R₁ t)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e₁, mul_inv_cancel_right]
  have x := hX _ hu
  have a₁ : ((R₁ t)⁻¹).val * (R₁ m).val = (R₁ (t⁻¹ * m * t)).val * ((R₁ t)⁻¹).val := by
    simpa using congrArg Units.val e₁'
  have a₂ : (R₂ m).val * (R₂ t).val = (R₂ t).val * (R₂ (t⁻¹ * m * t)).val := by
    simpa using congrArg Units.val e₂
  show (R₂ t).val * X * ((R₁ t)⁻¹).val * _ = _ * ((R₂ t).val * X * ((R₁ t)⁻¹).val)
  rw [mul_assoc, mul_assoc, a₁, ← mul_assoc X, x]
  simp only [← mul_assoc]
  rw [a₂]

lemma ex_eig [IsAlgClosed E] (h₁ : IsHom S R₁) (h₂ : IsHom S R₂) (hN : N ≤ S)
    (nm : ∀ g ∈ S, ∀ u ∈ N, g * u * g⁻¹ ∈ N) {t : G} (ht : t ∈ S) {X₀} (h0 : X₀ ∈ Tw N R₁ R₂)
    (x0 : X₀ ≠ 0) :
    ∃ (φ : Matrix (Fin n) (Fin n) E) (μ : E), φ ≠ 0 ∧ φ ∈ Tw N R₁ R₂ ∧
      (R₂ t).val * φ = μ • (φ * (R₁ t).val) := by
  let f : Module.End E (Tw N R₁ R₂) :=
    (cj R₁ R₂ t).restrict fun X hX => tw_conj h₁ h₂ hN nm ht hX
  have : Nontrivial (Tw N R₁ R₂) := ⟨⟨⟨X₀, h0⟩, 0, fun e => x0 (congrArg Subtype.val e)⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  refine ⟨v.1, μ, fun e => hv.2 (Subtype.ext e), v.2, ?_⟩
  have e : (R₂ t).val * v.1 * ((R₁ t)⁻¹).val = μ • v.1 := congrArg Subtype.val hv.apply_eq_smul
  have i : ((R₁ t)⁻¹).val * (R₁ t).val = 1 := by simp
  rw [← Matrix.smul_mul, ← e, mul_assoc _ _ (R₁ t).val, i, mul_one]

def IntertwinesUpToScalar₂ (R₁ R₂ : Rep n E) (φ : Matrix (Fin n) (Fin n) E) (h : G) (z : E) : Prop :=
  (R₂ h).val * φ = z • (φ * (R₁ h).val)

lemma IntertwinesUpToScalar₂.mul {φ} (h₁ : IsHom S R₁) (h₂ : IsHom S R₂) {a b z w} (ha : a ∈ S) (hb : b ∈ S)
    (p : IntertwinesUpToScalar₂ R₁ R₂ φ a z) (q : IntertwinesUpToScalar₂ R₁ R₂ φ b w) : IntertwinesUpToScalar₂ R₁ R₂ φ (a * b) (z * w) := by
  unfold IntertwinesUpToScalar₂ at *
  rw [h₁ a ha b hb, h₂ a ha b hb, Units.val_mul, Units.val_mul, mul_assoc, q, Matrix.mul_smul, ← mul_assoc, p,
    Matrix.smul_mul, smul_smul, mul_assoc, mul_comm w z]

lemma IntertwinesUpToScalar₂.uniq {φ : Matrix (Fin n) (Fin n) E} (hφ : φ ≠ 0) {a z w} (p : IntertwinesUpToScalar₂ R₁ R₂ φ a z)
    (q : IntertwinesUpToScalar₂ R₁ R₂ φ a w) : z = w := by
  unfold IntertwinesUpToScalar₂ at *
  have e : (z - w) • (φ * (R₁ a).val) = 0 := by rw [sub_smul, ← p, ← q, sub_self]
  rcases smul_eq_zero.1 e with e | e
  · exact sub_eq_zero.1 e
  · refine absurd ?_ hφ
    have i : (R₁ a).val * ((R₁ a)⁻¹).val = 1 := by simp
    rw [← mul_one φ, ← i, ← mul_assoc, e, zero_mul]

lemma complemented_of_irr (irr : Irr S R₁) : IsCompletelyReducibleOn S R₁ := fun U hU => (irr U hU).elim
  (fun e => ⟨⊤, fun _ _ _ _ => trivial, e ▸ isCompl_bot_top⟩)
  (fun e => ⟨⊥, fun g _ v hv => by
    rw [(Submodule.mem_bot E).1 hv, Matrix.mulVec_zero]; exact Submodule.zero_mem _, e ▸ isCompl_top_bot⟩)

lemma mat_eq_zero {φ : Matrix (Fin n) (Fin n) E} (h : ∀ v, φ *ᵥ v = 0) : φ = 0 :=
  Matrix.mulVec_injective (funext fun v => by rw [h v, Matrix.zero_mulVec])

lemma unit_of_P (h : Irr S R₁) {φ : Matrix (Fin n) (Fin n) E} (hφ : φ ≠ 0)
    (P : ∀ g ∈ S, ∃ z : E, z ≠ 0 ∧ IntertwinesUpToScalar₂ R₁ R₂ φ g z) : IsUnit φ := by
  have st : ∀ g ∈ S, ∀ v ∈ LinearMap.ker φ.mulVecLin, (R₁ g).val *ᵥ v ∈ LinearMap.ker φ.mulVecLin := by
    intro g hg v hv
    obtain ⟨z, z0, p⟩ := P g hg
    have hv' : φ *ᵥ v = 0 := by simpa using hv
    have e : φ * (R₁ g).val = z⁻¹ • ((R₂ g).val * φ) := by
      unfold IntertwinesUpToScalar₂ at p; rw [p, smul_smul, inv_mul_cancel₀ z0, one_smul]
    show φ *ᵥ ((R₁ g).val *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, e, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hv', Matrix.mulVec_zero, smul_zero]
  rcases h _ st with e | e
  · exact Matrix.mulVec_injective_iff_isUnit.1 (LinearMap.ker_eq_bot.1 e)
  · exact absurd (mat_eq_zero fun v => by
      have : v ∈ LinearMap.ker φ.mulVecLin := e ▸ Submodule.mem_top
      simpa using this) hφ

lemma tr_of_P {u : (Matrix (Fin n) (Fin n) E)ˣ} {g z} (p : IntertwinesUpToScalar₂ R₁ R₂ u.val g z) :
    (R₂ g).val.trace = z * (R₁ g).val.trace := by
  have e : (R₂ g).val = z • (u.val * (R₁ g).val * (u⁻¹).val) := by
    rw [← Matrix.smul_mul, ← show _ = z • _ from p, mul_assoc, Units.mul_inv, mul_one]
  rw [e, Matrix.trace_smul, smul_eq_mul]
  congr 1
  rw [Matrix.trace_mul_cycle, Units.inv_mul, one_mul]

theorem core [IsAlgClosed E] [CharZero E] (hn : n.Prime) (n2 : n ≠ 2) (h₁ : IsHom S R₁) (h₂ : IsHom S R₂)
    (hN : N ≤ S) (nm : ∀ g ∈ S, ∀ u ∈ N, g * u * g⁻¹ ∈ N) (idx : N.relIndex S = n) (irr : Irr S R₁)
    (c₂ : IsCompletelyReducibleOn S R₂) (eN : ∀ g ∈ N, (R₁ g).val.trace = (R₂ g).val.trace) (s : G)
    (hs : ∀ g ∈ S, s * g * s⁻¹ * g⁻¹ ∈ N) (a : G → E)
    (p₁ : ∀ g ∈ S, a g * (R₁ (s * g * s⁻¹)).val.trace = (R₁ g⁻¹).val.trace)
    (p₂ : ∀ g ∈ S, a g * (R₂ (s * g * s⁻¹)).val.trace = (R₂ g⁻¹).val.trace) :
    ∃ X : GL (Fin n) E, ∀ g ∈ S, X.val * (R₁ g).val = (R₂ g).val * X.val := by
  have c₁ : IsCompletelyReducibleOn S R₁ := complemented_of_irr irr
  have k₁ : IsHom N R₁ := fun a ha b hb => h₁ a (hN ha) b (hN hb)
  have k₂ : IsHom N R₂ := fun a ha b hb => h₂ a (hN ha) b (hN hb)
  obtain ⟨X, hX⟩ := bn k₁ k₂ (completelyReducible_of_normal h₁ hN nm c₁) (completelyReducible_of_normal h₂ hN nm c₂) eN
  have : (N.subgroupOf S).Normal := ⟨fun u hu g => by
    rw [Subgroup.mem_subgroupOf] at hu ⊢
    simpa using nm g g.2 u hu⟩
  have : Fact n.Prime := ⟨hn⟩
  have card : Nat.card (S ⧸ N.subgroupOf S) = n := idx
  have : Finite (S ⧸ N.subgroupOf S) := Nat.finite_of_card_ne_zero (card ▸ hn.ne_zero)
  have : Nontrivial (S ⧸ N.subgroupOf S) := Finite.one_lt_card_iff_nontrivial.1 (card ▸ hn.one_lt)
  obtain ⟨q, hq⟩ := exists_ne (1 : S ⧸ N.subgroupOf S)
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨φ, μ, φ0, φN, φt⟩ := ex_eig h₁ h₂ hN nm t.2 (X₀ := X.val) (fun m hm => hX m hm)
    (have : Nonempty (Fin n) := ⟨⟨0, hn.pos⟩⟩; X.ne_zero)
  have PN : ∀ m ∈ N, IntertwinesUpToScalar₂ R₁ R₂ φ m 1 := fun m hm => by
    rw [IntertwinesUpToScalar₂, one_smul]; exact (φN m hm).symm
  have Ppow : ∀ k : ℕ, IntertwinesUpToScalar₂ R₁ R₂ φ ((t : G) ^ k) (μ ^ k) := fun k => by
    induction k with
    | zero => simpa using PN 1 N.one_mem
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact ih.mul h₁ h₂ (pow_mem t.2 k) t.2 φt
  have tn : (t : G) ^ n ∈ N := by
    have e : ((t : S ⧸ N.subgroupOf S)) ^ n = 1 := card ▸ pow_card_eq_one'
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at e
    simpa using e
  have μn : μ ^ n = 1 := (Ppow n).uniq φ0 (PN _ tn)
  have Pall : ∀ g ∈ S, ∃ z : E, z ^ n = 1 ∧ IntertwinesUpToScalar₂ R₁ R₂ φ g z := fun g hg => by
    obtain ⟨k, hk⟩ := mem_powers_of_prime_card card (g' := ((⟨g, hg⟩ : S) : S ⧸ N.subgroupOf S)) hq
    replace hk : (t : S ⧸ N.subgroupOf S) ^ k = ((⟨g, hg⟩ : S) : S ⧸ N.subgroupOf S) := hk
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq, Subgroup.mem_subgroupOf] at hk
    have hm : ((t : G) ^ k)⁻¹ * g ∈ N := by simpa using hk
    refine ⟨μ ^ k, by rw [← pow_mul, mul_comm, pow_mul, μn, one_pow], ?_⟩
    have := (Ppow k).mul h₁ h₂ (pow_mem t.2 k) (hN hm) (PN _ hm)
    simpa using this
  have uφ : IsUnit φ := unit_of_P irr φ0 fun g hg => (Pall g hg).imp fun z p =>
    ⟨fun e => by
      have := p.1; rw [e, zero_pow hn.ne_zero] at this; exact zero_ne_one this, p.2⟩
  obtain ⟨u, rfl⟩ := uφ
  have key : ∀ g ∈ S, (R₁ g⁻¹).val.trace = (R₂ g⁻¹).val.trace := fun g hg => by
    obtain ⟨z, zn, p⟩ := Pall g hg
    obtain ⟨w, -, q⟩ := Pall g⁻¹ (inv_mem hg)
    have zw : z * w = 1 := by
      have := p.mul h₁ h₂ hg (inv_mem hg) q
      rw [mul_inv_cancel] at this
      exact this.uniq φ0 (PN 1 N.one_mem)
    have hm := hs g hg
    have e : s * g * s⁻¹ = s * g * s⁻¹ * g⁻¹ * g := by group
    have p' : IntertwinesUpToScalar₂ R₁ R₂ u.val (s * g * s⁻¹) z := by
      have := (PN _ hm).mul h₁ h₂ (hN hm) hg p
      rwa [← e, one_mul] at this
    have T₁ := tr_of_P p'
    have T₂ := tr_of_P q
    have A₁ := p₁ g hg
    have A₂ := p₂ g hg
    rw [T₁] at A₂
    rw [T₂] at A₂ ⊢
    have B : (z - w) * (R₁ g⁻¹).val.trace = 0 := by
      rw [sub_mul, ← A₂, ← A₁]; ring
    rcases mul_eq_zero.1 B with B | B
    · have zw' : z = w := sub_eq_zero.1 B
      obtain ⟨k, rfl⟩ := hn.odd_of_ne_two n2
      have z2 : z ^ 2 = 1 := by rw [sq]; nth_rw 2 [zw']; exact zw
      have z1 : z = 1 := by
        rw [pow_succ, pow_mul, z2, one_pow, one_mul] at zn; exact zn
      rw [← zw', z1, one_mul]
    · rw [B, mul_zero]
  exact bn h₁ h₂ c₁ c₂ fun g hg => by simpa using key g⁻¹ (inv_mem hg)

end DworkFamily.BrauerNesbittSubgroup
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace T

theorem cliff : Cliff := by
  intro l n c _ L M R₁ R₂ hn n2 gal hLM idx comm ⟨s, hs, hsL⟩ r₁ r₂ irr ss e₁ e₂ cp g hg
  have : Nonempty (Fin n) := ⟨⟨0, hn.pos⟩⟩
  have hN : Gal M ≤ Gal L := Gal_anti hLM
  have hK : Gal L ≤ Gal (kp L) := Gal_anti inf_le_left
  obtain ⟨X, hX⟩ := BrauerNesbittSubgroup.core (E := Ql l) hn n2 r₁.1.gen r₂.1.gen hN
    (fun g hg u hu => gal.2 g (hK hg) u hu) idx irr ss
    (fun g hg => by simp only [Matrix.trace_eq_neg_charpoly_nextCoeff, cp g hg]) s (comm s hs)
    (fun g => eps l g ^ c) (fun g hg => e₁ s hs hsL g hg) (fun g hg => e₂ s hs hsL g hg)
  have e : (gen R₂ g).val = X.val * (gen R₁ g).val * (X.val)⁻¹ := by
    rw [hX g hg, ← Matrix.coe_units_inv, mul_assoc, Units.mul_inv, mul_one]
  rw [e, Matrix.charpoly_units_conj]

end T
end DworkFamily

end
end
