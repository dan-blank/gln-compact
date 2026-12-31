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

def Dg' (l m : ℕ) (K : Fld) (D : Set (Ideal Zb)) : Prop :=
  IsSplitPlaceSetAwayFromEll l K D ∧ Two D ∅ ∧ ∀ P ∈ D, GaloisComparison.qq K P ≡ 1 [MOD 4 * m]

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

lemma tr_of_P {u : (Matrix (Fin n) (Fin n) E)ˣ} {g z} (p : IntertwinesUpToScalar₂ R₁ R₂ u.val g z) :
    (R₂ g).val.trace = z * (R₁ g).val.trace := by
  have e : (R₂ g).val = z • (u.val * (R₁ g).val * (u⁻¹).val) := by
    rw [← Matrix.smul_mul, ← show _ = z • _ from p, mul_assoc, Units.mul_inv, mul_one]
  rw [e, Matrix.trace_smul, smul_eq_mul]
  congr 1
  rw [Matrix.trace_mul_cycle, Units.inv_mul, one_mul]

end DworkFamily.BrauerNesbittSubgroup
end
end
