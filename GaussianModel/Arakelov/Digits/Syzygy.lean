import GaussianModel.Arakelov.Digits.ThickDiagonalResolution
import GaussianModel.Arakelov.Digits.DiagonalChains

noncomputable section
namespace Arakelov.Digit
open Finset Filter Matrix RamanujanBound RamanujanBound.Variety
open Fintype (card)
open MvPowerSeries (C monomial)

namespace Setup
variable {k J : Type} [CommRing k] {d l t c N : ℕ} {X : Variety k} [e : Standard X] [base : Base X d] (S : Setup d X) (ω : S.square.ι) {a b g : X.G}

@[irreducible] def shift := (S.exists_shift ω).choose

theorem shift_inl (r) : (S.shift ω).θ (S.inl ω r) = ((S.T ω.1).θ r).map (S.inl ω) := by rw [shift]; exact (S.exists_shift ω).choose_spec.1 r
@[simp] theorem shift_inr (r) : (S.shift ω).θ (S.inr ω r) = C (S.inr ω r) := by rw [shift]; exact (S.exists_shift ω).choose_spec.2 r

variable {S} {T : Fin (l + 1) → ℕ}

variable (S) in
structure Models (c : ℕ) (ω : S.square.ι) (T : Fin (l + 1) → ℕ) (K : ∀ n : ℕ+, Submodule (S.square.R ω) ((Fin l → S.F.V ((n : ℕ) • S.leg c)) → S.square.R ω)) : Prop where
  mem {n : ℕ+} {g b : X.G} {f : _} : S.High c g → S.High c b → S.F.Ker (T · * n) ((n : ℕ) • g) ((n : ℕ) • b) f → S.square.π ω ∘ f ∈ K n
  out : ∃ N : ℕ, ∀ {n : ℕ+} {g b} {f : _ → _}, S.High c g → S.High c b → (∀ z, f z ∈ (X.prod X).deg ((n : ℕ) • g, (n : ℕ) • b)) → S.square.π ω ∘ f ∈ K n →
    S.F.Ker (T · * n) ((n : ℕ) • (g + N • (S.𝒜.s ω.1).deg)) ((n : ℕ) • (b + N • (S.𝒜.s ω.2).deg)) ((S.square.s ω).val ^ (N * n) • f)

theorem High.chart (h : S.High c g) (α) (N : ℕ) : S.High c (g + N • (S.𝒜.s α).deg) := h.add (map_nsmul e.degree .. ▸ nsmul_nonneg (S.𝒜.pos α) _)

theorem square_mul {f} {n : ℕ} (m : f ∈ (X.prod X).deg (n • g, n • b)) (N) :
    (S.square.s ω).val ^ (N * n) * f ∈ (X.prod X).deg (n • (g + N • (S.𝒜.s ω.1).deg), n • (b + N • (S.𝒜.s ω.2).deg)) :=
  mul_deg (a := (N * n) • (S.𝒜.s ω.1).deg) (b := (N * n) • (S.𝒜.s ω.2).deg) ((X.prod X).pow_mem (S.square.s ω).mem _) m

theorem jet_of_thick {f} (m : f ∈ (X.prod X).deg (a, b)) (h : S.square.π ω f ∈ (S.shift ω).thick ((diagonal X).map (S.square.π ω)) t) (γ : Mono d t) :
    ∃ N : ℕ, S.π ω.1 (S.𝒜.s ω.2).val ^ N * cut t (S.jet ω.1 f) γ = 0 := by
  refine GaussianVarieties.Jets.exists_pow_mem (k := k) (J := ⊥) fun L _ _ p unit _ => ?_
  obtain ⟨q, hq⟩ := (S.𝒜.chart ω.2).desc L (p.comp (S.π ω.1)) unit
  choose w unit eq using hq
  simp only [AlgHom.comp_apply] at eq
  obtain ⟨φ, l, r⟩ : ∃ φ : S.square.R ω →+* L, (∀ r, φ (S.inl ω r) = p r) ∧ ∀ r, φ (S.inr ω r) = q r :=
    ⟨(Algebra.TensorProduct.productMap p q).toRingHom, Algebra.TensorProduct.productMap_left_apply p q, Algebra.TensorProduct.productMap_right_apply p q⟩
  have le : (diagonal X).map (S.square.π ω) ≤ RingHom.ker φ := Ideal.map_le_iff_le_comap.2 (diagonal_le fun g a ha b hb => by
    simp only [Ideal.mem_comap, RingHom.mem_ker, map_sub, map_mul, π_left, π_right, l, r, eq g a ha, eq g b hb]; ring)
  refine .trans ?_ (mul_eq_zero_of_right (w b) (le (Ideal.Quotient.eq_zero_iff_mem.1 (mem_high.1 h γ.1 γ.2)) : φ (cut t ((S.shift ω).θ (S.square.π ω f)) γ) = 0))
  refine pair_deg_induction m (fun x _ y hy => ?_) fun _ _ a b => by simp only [map_add, Pi.add_apply, mul_add, a, b]
  simp only [map_mul, π_left, π_right]; simp [cut, shift_inl, l, r, eq b y hy, mul_left_comm]

theorem Ample.first (h : S.Ample t c) {T : Fin 1 → ℕ} (le : T 0 ≤ t) (res : ∀ K : Submodule (S.square.R ω) (Unit → S.square.R ω), Resolved (fun n : ℕ+ => n) N fun _ => K) :
    ∃ K, S.Models c ω T K ∧ Resolved (fun n : ℕ+ => n) N K := by
  let J := (diagonal X).map (S.square.π ω)
  have minor {g a b} (p : a ∈ X.deg g) (q : b ∈ X.deg g) : S.inl ω (S.π _ a) * S.inr ω (S.π _ b) - S.inl ω (S.π _ b) * S.inr ω (S.π _ a) ∈ J := by
    simpa only [map_sub, map_mul, π_left, π_right] using Ideal.mem_map_of_mem (S.square.π ω) (minor_mem p q)
  have big := h.large high_leg t.zero_le
  obtain ⟨b, hb, ub, H⟩ := S.large.frac ω.1 _ big
  choose a ha eq using H
  obtain ⟨b', hb', ub'⟩ := S.𝒜.unit ω.2 _ big.nonneg
  obtain ⟨v, ev⟩ := ub.exists_left_inv; obtain ⟨v', ev'⟩ := (ub'.map (S.inr ω)).mul (ub.map (S.inl ω)) |>.exists_left_inv
  refine ⟨_, ?_, (S.shift ω).resolved_thick J (res _) (b := S.inr ω (S.π _ b)) (c := v' * S.inl ω (S.π _ b')) (ζ := fun j => S.inr ω (S.π _ (a j)) - S.inr ω (S.π _ b) * S.inl ω ((S.T _).z j))
    (by convert J.mul_mem_left v' (minor hb' hb) using 1; linear_combination ev') (S.shift_inr ..) (fun j => ⟨(J.unit_mul_mem_iff_mem (ub.map (S.inl ω))).1 (by
      convert minor hb (ha j) using 1; rw [eq, map_mul]; ring), by simp [shift_inl, Taylor.θ_z]; ring⟩) (.times (T 0))⟩
  obtain ⟨B, cancel⟩ := (eventually_all.2 fun α => eventually_all.2 fun β => eventually_cancel (S.π β (S.𝒜.s α).val)).exists
  refine ⟨fun _ _ k => Shift.pow_le_thick _ _ _ (Ideal.map_pow (S.square.π ω) .. ▸ Ideal.mem_map_of_mem _ ((Frame.link_iff (k.1 _)).1 (k.2 default))), T 0 + B,
    fun {n g b f} hg hb m mem => ⟨fun z => square_mul ω (m z) _, Unique.forall_iff.2 ((Frame.link_iff (square_mul ω (m _) _)).2 ?_)⟩⟩
  refine (Big.mem_iff ((h.large (hg.chart _ _) le).smul n) ((h.large (hb.chart _ _) le).smul n) (square_mul ω (m _) _)).2 fun δ => ?_
  have scal {α r f t} : S.jet α (right r * f) ∈ high t ↔ ∀ γ, S.π α r * cut t (S.jet α f) γ = 0 := by simp [mem_high, cut]
  obtain ⟨j, pow⟩ := (Big.exists_pow (α := ω.1) ((h.large hg le).smul n) (mul_deg (right_deg (X.pow_mem (S.𝒜.s ω.2).mem B)) (m default) (zero_add _) rfl)
    (scal.2 fun γ => have ⟨_, e⟩ := jet_of_thick ω (m _) mem γ; map_pow (S.π _) .. ▸ cancel _ _ _ _ e)).exists
  rw [← map_pow] at pow
  have near := (scal (r := (S.𝒜.s ω.1).val ^ B)).2 fun γ => map_pow (S.π δ) .. ▸ cancel ω.1 δ j _ (map_pow (S.π δ) .. ▸ scal.1 (S.jet_high δ pow) γ)
  obtain ⟨r, e⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_right B n.pos)
  rw [← cut_eq_zero, square_s, mul_pow, mul_assoc, map_mul, map_pow, jet_left, add_mul, ← cut_mul ((S.T δ).cut_binomial le_self_add _), cut_eq_zero, Nat.add_sub_cancel_left, e]
  exact Ideal.mem_of_dvd _ ⟨C (S.π δ (S.𝒜.s ω.1).val) ^ r * (S.T δ).binomial (T 0 * n + (B + r)) (T 0 * n) (S.π δ (S.𝒜.s ω.1).val) * C (S.π δ (S.𝒜.s ω.2).val) ^ (T 0 * n + r),
    by simp; ring⟩ near

theorem digits_of_coords {n : J → ℕ+} {V : J → Type} {f : ∀ j, V j → (X.prod X).A} {b : J → X.G} (m : ∀ j z, f j z ∈ (X.prod X).deg ((n j : ℕ) • a, b j))
    (h : Digits₁ (n ·) fun j (z : V j × S.F.V ((n j : ℕ) • a)) => S.F.coords _ (f j z.1) z.2) : Digits₁ (n ·) f := .of fun φ z => by
  have := S.F.gather_digits (u := (n <| φ ·)) (.smul .refl a) (v := fun j => S.F.coords ((n (φ j) : ℕ) • a) (f (φ j) (z j)))
    (.of fun ψ q => (h.seq (φ <| ψ ·) fun j => (z (ψ j), q j) :))
  exact this.congr fun j => S.F.gather_coords (m (φ j) (z j))

end Setup
end Arakelov.Digit
