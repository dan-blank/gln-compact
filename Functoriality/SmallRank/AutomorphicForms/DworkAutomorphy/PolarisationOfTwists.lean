import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.CharactersOverTowers
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Hypotheses
import Functoriality.SmallRank.Parts.Part03
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.InducedImage

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false
variable {N n u q : ℕ} [Fact q.Prime] {j : Qb →+* Ql q} {J : Jac q j}

lemma iso_gen {m : ℕ} {H : Subgroup G} {r r' : Rep m (Ol q)} (h : Iso H r r') : Iso H (gen r) (gen r') := by
  obtain ⟨X, hX⟩ := h
  exact ⟨Matrix.GeneralLinearGroup.map (algebraMap (Ol q) (Ql q)) X, fun g hg => by simp [gen, hX g hg, map_mul, map_inv]⟩

lemma iso_symm {A : Type} [CommRing A] {m : ℕ} {H : Subgroup G} {r r' : Rep m A} (h : Iso H r r') : Iso H r' r := by
  obtain ⟨X, hX⟩ := h
  exact ⟨X⁻¹, fun g hg => by rw [hX g hg]; group⟩

lemma iso_mono {A : Type} [CommRing A] {m : ℕ} {H H' : Subgroup G} {r r' : Rep m A} (le : H' ≤ H) (h : Iso H r r') :
    Iso H' r r' := by
  obtain ⟨X, hX⟩ := h
  exact ⟨X, fun g hg => hX g (le hg)⟩

lemma tr_iso {m : ℕ} {H : Subgroup G} {r r' : Rep m (Ol q)} (h : Iso H r r') {g : G} (hg : g ∈ H) :
    (gen r' g).val.trace = (gen r g).val.trace := by
  obtain ⟨X, hX⟩ := iso_gen h
  rw [hX g hg, Units.val_mul, Units.val_mul]
  exact Matrix.trace_units_conj _ _

lemma gen_tw_tr {m : ℕ} (R : Rep m (Ol q)) (θ : G → (Ol q)ˣ) (g : G) :
    (gen (TensorProductLifting.tw R θ) g).val.trace = ((θ g : Ol q) : Ql q) * (gen R g).val.trace := by
  have : (gen (TensorProductLifting.tw R θ) g).val = ((θ g : Ol q) : Ql q) • (gen R g).val := by
    show (TensorProductLifting.tw R θ g).val.map _ = _
    rw [CharacterTwistImage.tw_val]
    ext a b
    simp [gen]
  rw [this, Matrix.trace_smul, smul_eq_mul]

variable (F : Fam N n u q j J) {k : Fld} {c τ : Qb} {m : ℕ} {c₁ τ₁ : Zb}

lemma iso_sc (fk : FiniteDimensional ℚ k) (k0 : K0 N n u ≤ k) (ck : c ∈ k) (τk : τ ∈ k) (m0 : 0 < m)
    (hc : (c₁ : Qb) = c * (m : Qb) ^ N) (hτ : (τ₁ : Qb) = τ * m) : Iso (Gal k) (F.R c τ) (F.R c₁ τ₁) := by
  rw [hc, hτ]
  exact F.scale₃ k c τ m fk k0 ck τk (natCast_mem _ _) (by exact_mod_cast m0.ne')

lemma mem_c (ck : c ∈ k) (hc : (c₁ : Qb) = c * (m : Qb) ^ N) : (c₁ : Qb) ∈ k := by
  rw [hc]; exact mul_mem ck (pow_mem (natCast_mem _ _) _)
lemma mem_t (τk : τ ∈ k) (hτ : (τ₁ : Qb) = τ * m) : (τ₁ : Qb) ∈ k := by
  rw [hτ]; exact mul_mem τk (natCast_mem _ _)

lemma unr_sc (fk : FiniteDimensional ℚ k) (k0 : K0 N n u ≤ k) (ck : c ∈ k) (τk : τ ∈ k) (m0 : 0 < m)
    (hc : (c₁ : Qb) = c * (m : Qb) ^ N) (hτ : (τ₁ : Qb) = τ * m) {P : Ideal Zb} (hP : P.IsMaximal)
    (hq : (q : Zb) ∉ P) (hN : (N : Zb) ∉ P) (h0 : c₁ ∉ P) (h1 : τ₁ ^ N - c₁ ∉ P) : Unram k P (F.R c τ) := fun g hg => by
  obtain ⟨X, hX⟩ := iso_sc F fk k0 ck τk m0 hc hτ
  have e := F.unr k c₁ τ₁ P _ _ fk k0 (mem_c ck hc) (mem_t τk hτ) hP hq hN (good_mk h0 h1) g hg
  rw [hX g hg.2] at e
  have : F.R c τ g = X⁻¹ * (X * F.R c τ g * X⁻¹) * X := by group
  rw [this, e]; group

lemma tr_sc (fk : FiniteDimensional ℚ k) (k0 : K0 N n u ≤ k) (ck : c ∈ k) (τk : τ ∈ k) (m0 : 0 < m)
    (hc : (c₁ : Qb) = c * (m : Qb) ^ N) (hτ : (τ₁ : Qb) = τ * m) {P : Ideal Zb} (hP : P.IsMaximal)
    (hq : (q : Zb) ∉ P) (hN : (N : Zb) ∉ P) (h0 : c₁ ∉ P) (h1 : τ₁ ^ N - c₁ ∉ P) {φ : G} {r : ℕ}
    (hφ : IsFrob k P φ) (r0 : 0 < r) (hr : GaloisComparison.qq k P ^ r ≡ 1 [MOD N]) :
    (gen (F.R c τ) (φ⁻¹ ^ r)).val.trace = (-1) ^ (N - 2) *
      j (cnt N n u P (Ideal.Quotient.mk P c₁) (Ideal.Quotient.mk P τ₁) (GaloisComparison.qq k P ^ r)) := by
  rw [← F.frob k c₁ τ₁ P _ _ φ r fk k0 (mem_c ck hc) (mem_t τk hτ) hP hq hN (good_mk h0 h1) hφ r0 hr]
  exact (tr_iso (iso_sc F fk k0 ck τk m0 hc hτ) (pow_mem (inv_mem hφ.1) r)).symm

lemma box_sc (hLw : LocalLiftingRing.Laws PadicHodge.D) (fk : FiniteDimensional ℚ k) (k0 : K0 N n u ≤ k) (ck : c ∈ k) (τk : τ ∈ k) (m0 : 0 < m)
    (hc : (c₁ : Qb) = c * (m : Qb) ^ N) (hτ : (τ₁ : Qb) = τ * m) {P : Ideal Zb} (hP : P.IsMaximal)
    (hq : (q : Zb) ∈ P) (hN : (N : Zb) ∉ P) (h0 : c₁ ∉ P) (h1 : τ₁ ^ N - c₁ ∉ P)
    (r : IsRep (Gal k) (F.R c τ)) (r₁ : IsRep (Gal k) (F.R c₁ τ₁)) : TameTaylorWilesSystems.Box n (N - 2) k P (F.R c τ) := by
  obtain ⟨a, M, b, d⟩ := F.cris k c₁ τ₁ P _ _ fk k0 (mem_c ck hc) (mem_t τk hτ) hP hq hN (good_mk h0 h1)
  have t : LocalLiftingRing.At q k P := ⟨fk, hP, hq⟩
  have h := hLw.res n q k k P _ _ t t le_rfl (r₁.mono loc_le) (r.mono loc_le)
    (iso_mono loc_le (iso_gen (iso_symm (iso_sc F fk k0 ck τk m0 hc hτ))))
  exact ⟨h.1 a, M, h.2 M b, d⟩

end ClearedFamilyPolarisation

namespace ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false
variable {l n : ℕ} [Fact l.Prime]

def RemainingBadPlaces (l : ℕ) (D : Set (Ideal Zb)) (B : Finset ℕ) : Set (Ideal Zb) :=
  {P | P.IsMaximal ∧ ¬ Off B P ∧ P ∉ D ∧ (l : Zb) ∉ P}

end ClearedFamilyPolarisation
end DworkFamily
