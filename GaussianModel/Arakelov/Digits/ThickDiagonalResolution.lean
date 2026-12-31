import GaussianModel.Arakelov.Digits.VanishingSections
import GaussianModel.Ramanujan.Variety.Smooth.RegularLocalRings
import GaussianModel.Ramanujan.Variety.Koszul.StableAnnihilator.Main
import Mathlib.RingTheory.RegularLocalRing.Polynomial

noncomputable section
namespace Arakelov.Digit
open Finset Filter Matrix RamanujanBound RamanujanBound.Variety TensorProduct
open MvPowerSeries (C monomial)
variable {k I R : Type} [CommRing k] [CommRing R] {d N : ℕ} {X : Variety k} {u : I → ℕ}

theorem high_iff {t} {f g : Series d R} (h : f - g ∈ high t) : f ∈ high t ↔ g ∈ high t := by rw [← cut_eq_zero, cut_eq.2 h, cut_eq_zero]

namespace Shift
variable (T : Shift R d) (J : Ideal R)

def modulo := (MvPowerSeries.map (Ideal.Quotient.mk J)).comp T.θ

def thick (t : ℕ) : Ideal R := (high t).comap (T.modulo J)

theorem pow_le_thick (t) : J ^ t ≤ T.thick J t :=
  (Ideal.pow_right_mono (fun r m => by simpa [modulo, mem_high_one, T.const, Ideal.Quotient.eq_zero_iff_mem]) t).trans ((Ideal.le_comap_pow ..).trans (Ideal.comap_mono high_pow))

theorem resolved_thick (h : Resolved u N fun _ => Submodule.comap (.proj () : (Unit → R) →ₗ[R] R) J) {b c} {ζ : Fin d → R} (inv : b * c - 1 ∈ J) (θb : T.θ b = C b)
    (θζ : ∀ j, ζ j ∈ J ∧ T.θ (ζ j) = C (ζ j) - C b * .X j) {t} (ht : Short u t) {V : I → Type} [∀ i, Fintype (V i)] [CardHasFewDigits u V] [∀ i, Unique (V i)] :
    Resolved u N fun i => Submodule.comap (.proj default : (V i → R) →ₗ[R] R) (T.thick J (t i)) := by
  obtain ⟨_, v, hv, one⟩ := (eventually_radical (s := ![b, b * c - 1]) (z := 1) (Ideal.le_radical (Ideal.mem_span_range_iff_exists_fun.2 ⟨![c, -1], by simp; ring⟩))
    (ht.add (.const 1)) (by simp)).exists
  let r (i) (γ : Mono d (t i)) := v 0 i * b ^ (t i + 1 - γ.1.degree) * ∏ j, ζ j ^ γ.1 j
  let q := MvPowerSeries.map (σ := Fin d) (Ideal.Quotient.mk J)
  have key (i) (w : Mono d (t i) → R) : T.modulo J (w ⬝ᵥ r i) - q (T.σ (poly w)) ∈ high (t i) := by
    have : T.modulo J (w ⬝ᵥ r i) = T.modulo J (v 0 i * b ^ (t i + 1)) * q (T.σ (poly w)) := by
      simp only [dotProduct, poly_apply, map_sum, mul_sum]
      refine sum_congr rfl fun γ _ => ?_
      have this j : q (T.θ (ζ j)) = q (C b) * -.X j := by simp [q, θζ, Ideal.Quotient.eq_zero_iff_mem.2 (θζ j).1]
      rw [← pow_sub_mul_pow b (γ.2.le.trans (Nat.le_succ _)), MvPowerSeries.monomial_eq', Finsupp.prod_pow]
      simp only [r, show T.modulo J = q.comp T.θ from rfl, RingHom.comp_apply, map_mul, map_prod, map_pow, this, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, θb, ← Finsupp.degree_eq_sum]
      simp [q]; ring
    rw [this, ← sub_one_mul, ← map_one (T.modulo J), ← map_sub]
    exact Ideal.mul_mem_right _ _ (T.pow_le_thick J _ (Ideal.mem_of_dvd _ ⟨-v 1 i * (b * c - 1), by have := one i; simp at this; linear_combination -this⟩ (J.pow_mem_pow inv _)))
  have iff {t} (f : Series d R) : q f ∈ high t ↔ ∀ γ : Mono d t, cut t f γ ∈ J := by simp [mem_high, q, cut, Ideal.Quotient.eq_zero_iff_mem]
  have const {t} (x : R) : q (T.σ (poly (cut t (C x)))) - T.modulo J x ∈ high t := by
    simpa using! le_trans (swap_high (θ := T.θ) (cut_eq.1 (cut_poly (cut t (C x))))) (MvPowerSeries.le_order_map (Ideal.Quotient.mk J))
  have := cardHasFewDigits_monomials_of_short (d := d) ht
  refine (h.jets T ht).retract ⟨fun i => .funLeft R R Prod.snd ∘ₗ cut (t i) ∘ₗ monomial 0 ∘ₗ .proj default, fun i => vecMulLinear (.of fun γ _ => r i γ) ∘ₗ .funLeft R R ((), ·), 0,
    fun _ _ _ h => .of fun φ γ => (Admits.C (h.seq φ fun _ => default)).cut (ht.comp _) (γ · |>.2), (Tidy.vecMul (.of fun φ γ _ => ?_)).comp (.index fun _ => ((), ·)), .zero,
    fun i x m => ⟨((iff _).1 ((high_iff (R := R ⧸ J) (const (t := t i) (x default))).2 m) :), rfl⟩, fun i w m => ((high_iff (R := R ⧸ J) (key i (w ⟨(), ·⟩))).2 ((iff (T.σ (poly (w ⟨(), ·⟩)))).2 m) :), fun i x => ?_⟩
  · exact (((hv 0).comp φ).mul (.power b (((ht.add (.const 1)).comp φ).mono fun _ => Nat.sub_le ..))).mul
      (.finset_prod fun j _ => .power _ ((ht.comp φ).mono fun i => (Finsupp.le_degree ..).trans (γ i).2.le))
  · have := neg_mem (add_mem (key i (cut _ (C (x default)))) (const (x default)))
    rw [sub_add_sub_cancel, neg_sub, ← map_sub] at this
    exact (congrArg (· ∈ T.thick J (t i)) (sub_zero _)).mpr this

end Shift

namespace Setup
variable [e : Standard X] [base : Base X d] (S : Setup d X)

@[implicit_reducible] def square : Atlas (X.prod X) (box S.x S.x).deg where
  ι := S.𝒜.ι × S.𝒜.ι
  order := inferInstanceAs (LinearOrder (S.𝒜.ι ×ₗ S.𝒜.ι))
  chart ω := (S.𝒜.chart ω.1).prod (S.𝒜.chart ω.2)
  cover z := have ⟨α, a⟩ := S.𝒜.cover ((X.fst X).pt z); have ⟨β, b⟩ := S.𝒜.cover ((X.snd X).pt z)
    ⟨(α, β), by
      convert z.isPrime.mul_notMem (mt ((X.fst X).mem_pt (S.𝒜.s α).mem).2 a) (mt ((X.snd X).mem_pt (S.𝒜.s β).mem).2 b)
      exact .symm ((Algebra.TensorProduct.tmul_mul_tmul ..).trans (by simp))⟩

variable (ω : S.square.ι)

def inl : S.R ω.1 →+* S.square.R ω := algebraMap _ (S.R ω.1 ⊗[k] S.R ω.2)
def inr : S.R ω.2 →+* S.square.R ω := (Algebra.TensorProduct.includeRight (A := S.R ω.1)).toRingHom

@[simp] theorem π_left (a) : S.square.π ω (left a) = S.inl ω (S.π ω.1 a) := congrArg (S.π ω.1 a ⊗ₜ[k] ·) (map_one (S.π ω.2))
@[simp] theorem π_right (a) : S.square.π ω (right a) = S.inr ω (S.π ω.2 a) := congrArg (· ⊗ₜ[k] S.π ω.2 a) (map_one (S.π ω.1))

theorem square_s : (S.square.s ω).val = left (S.𝒜.s ω.1).val * right (S.𝒜.s ω.2).val := .symm ((Algebra.TensorProduct.tmul_mul_tmul ..).trans (by simp; rfl))

theorem exists_shift : ∃ T : Shift (S.square.R ω) d, (∀ r, T.θ (S.inl ω r) = ((S.T ω.1).θ r).map (S.inl ω)) ∧ ∀ r, T.θ (S.inr ω r) = C (S.inr ω r) :=
  ((S.T ω.1).exists_tensor (R' := S.R ω.2) (S.T ω.1).linear).imp fun _ h => ⟨fun r => (h r 1).trans (mul_one _), fun r => (h 1 r).trans (by simp; rfl)⟩

end Setup
end Arakelov.Digit
