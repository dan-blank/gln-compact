import Functoriality.SmallRank.AutomorphicForms.CellEstimates.GaussExpansion
import Functoriality.SmallRank.AutomorphicForms.WeilRepresentation.HeisenbergAction
import Functoriality.SmallRank.AutomorphicForms.CellEstimates.Lemmas
section
open NumberField Matrix MeasureTheory
open scoped ENNReal
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ} {𝓛 : Type}

structure AdeleModel (S : Finset (FinitePrime F)) (n : ℕ) (A : Type) [CommRing A] [Algebra F A]
    [MeasurableSpace (Fin n → A)] (μ : Measure (Fin n → A)) (O : Subring A)
    (ψ : AddChar A Circle) : Prop where
  int_iff : ∀ x : F, algebraMap F A x ∈ O ↔ x ∈ SIntegerRing₂ S
  den : ∀ a : A, ∃ D : 𝓞 F, PrimeTo S D ∧ algebraMap F A D * a ∈ O
  triv : ∀ z ∈ O, ψ z = 1
  ann : ∃ e : 𝓞 F, PrimeTo S e ∧ ∀ x : A, (∀ z ∈ O, ψ (x * z) = 1) → algebraMap F A e * x ∈ O
  meas : ∀ r M, MeasurableSet (cosetO (n := n) O r M)
  vol_ne_zero : μ (cosetO O 0 1) ≠ 0
  vol_ne_top : μ (cosetO O 0 1) ≠ ⊤
  vol : ∀ M : 𝓞 F, PrimeTo S M →
    μ (cosetO O 0 (algebraMap F A M)) * ENNReal.ofReal (nrm M ^ n) = μ (cosetO O 0 1)

section
variable {A : Type} [CommRing A] [Algebra F A] [MeasurableSpace (Fin n → A)]
  {μ : Measure (Fin n → A)} {O : Subring A} {ψ : AddChar A Circle}

theorem AdeleModel.size (h : AdeleModel S n A μ O ψ) {N M : 𝓞 F} (hN : PrimeTo S N)
    (hM : PrimeTo S M) {c : ℂ} (hc : ‖c‖ₑ ^ 2 * μ (cosetO O 0 (algebraMap F A M)) ≤
      μ (cosetO O 0 (algebraMap F A N))) : ‖c‖ ≤ (nrm M / nrm N) ^ ((n : ℝ) / 2) := by
  have hN0 := nrm_pos hN.1
  have hM0 := nrm_pos hM.1
  have h1 : ‖c‖ₑ ^ 2 * ENNReal.ofReal (nrm N ^ n) * μ (cosetO O 0 1) ≤
      ENNReal.ofReal (nrm M ^ n) * μ (cosetO O 0 1) := by
    calc _ = ‖c‖ₑ ^ 2 * μ (cosetO O 0 (algebraMap F A M)) *
          (ENNReal.ofReal (nrm M ^ n) * ENNReal.ofReal (nrm N ^ n)) := by
          rw [← h.vol M hM]; ring
      _ ≤ μ (cosetO O 0 (algebraMap F A N)) *
          (ENNReal.ofReal (nrm M ^ n) * ENNReal.ofReal (nrm N ^ n)) := by gcongr
      _ = _ := by rw [← h.vol N hN]; ring
  rw [ENNReal.mul_le_mul_iff_left h.vol_ne_zero h.vol_ne_top, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity), ← le_div_iff₀ (by positivity), ← div_pow] at h1
  rw [show (n : ℝ) / 2 = n * (1 / 2) by ring, Real.rpow_mul (by positivity), Real.rpow_natCast,
    ← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le h1
end

end CellEstimates
end
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ} {𝓛 : Type}

theorem tsum_le_of_inj {α β : Type} {Q : β → Prop} {w : β → ℝ}
    (hs : Summable fun y : {y // Q y} => w y) (hw : ∀ y, 0 ≤ w y) (τ : α → β)
    (hτ : Function.Injective τ) (g : α → ℝ) (hg : ∀ x, 0 ≤ g x) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x, g x ≠ 0 → Q (τ x) ∧ g x ≤ a * w (τ x)) :
    Summable g ∧ ∑' x, g x ≤ a * ∑' y : {y // Q y}, w y := by
  have h1 : Summable ({y | Q y}.indicator w) := summable_subtype_iff_indicator.1 hs
  have h2 : ∑' y : {y // Q y}, w y = ∑' y, {y | Q y}.indicator w y := tsum_subtype {y | Q y} w
  have h0 : ∀ y, 0 ≤ {y | Q y}.indicator w y := Set.indicator_nonneg fun y _ => hw y
  have h3 : ∀ x, g x ≤ a * {y | Q y}.indicator w (τ x) := fun x => by
    by_cases hx : g x = 0
    · rw [hx]; exact mul_nonneg ha (h0 _)
    · rw [Set.indicator_of_mem (show τ x ∈ {y | Q y} from (h x hx).1)]; exact (h x hx).2
  have h4 := h1.mul_left a
  have h5 : Summable g := Summable.of_nonneg_of_le hg h3 (h4.comp_injective hτ)
  refine ⟨h5, ?_⟩
  rw [h2, ← tsum_mul_left]
  exact h5.tsum_le_tsum_of_inj τ hτ (fun _ _ => mul_nonneg ha (h0 _)) h3 h4

theorem one_add_ynorm_le_bracket (c c' : Matrix (Fin n) (Fin n) F) (T : ℕ) (g : ArchimedeanComponent₃ F n)
    (y : Fin n → F) (σ : RPl F) : 1 + realPlaceEuclideanNorm c c' T g y σ ≤ archimedeanBracket c c' T g y := by
  classical
  have h0 : ∀ τ, 0 ≤ realPlaceEuclideanNorm c c' T g y τ := fun τ => Real.sqrt_nonneg _
  rw [archimedeanBracket, ← Finset.mul_prod_erase _ _ (Finset.mem_univ σ)]
  refine le_mul_of_one_le_right (by linarith [h0 σ]) ?_
  calc (1 : ℝ) = ∏ _τ ∈ Finset.univ.erase σ, 1 := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun τ _ => by linarith [h0 τ]

theorem one_le_bracket (c c' : Matrix (Fin n) (Fin n) F) (T : ℕ) (g : ArchimedeanComponent₃ F n)
    (y : Fin n → F) : 1 ≤ archimedeanBracket c c' T g y := by
  have h0 : ∀ τ, 0 ≤ realPlaceEuclideanNorm c c' T g y τ := fun τ => Real.sqrt_nonneg _
  calc (1 : ℝ) = ∏ _τ : RPl F, 1 := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun τ _ => by linarith [h0 τ]

theorem Lemma41.abs_realPlace_le_mul_archimedeanBracket_sub_one {fr : Frames S n 𝓛} {d : ℕ} {c₀ C : ℝ} (h : Lemma41 fr d c₀ C) (L : 𝓛)
    {T : ℕ} (hT : 1 ≤ T) {g : ArchimedeanComponent₃ F n} (hg : ∀ σ, (g σ).det ≠ 0) (y : Fin n → F) (σ : RPl F)
    (i : Fin n) : |σ (y i)| ≤ C * htH (fr.c L) (fr.c' L) * T * gnorm g *
      (archimedeanBracket (fr.c L) (fr.c' L) T g y - 1) := by
  refine (h.y_le L T g y σ i hT hg).trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · linarith [one_add_ynorm_le_bracket (fr.c L) (fr.c' L) T g y σ]
  · have := h.one_le_C
    have := h.c₀_pos.le.trans (h.H_ge L)
    have := h.c₀_pos.le.trans (h.gnorm_ge g hg)
    positivity

theorem Lemma41.sq_le_cellHeightBound {P : Type} [TopologicalSpace P] {fr : Frames S n 𝓛} {d : ℕ} {c₀ C : ℝ}
    (h : Lemma41 fr d c₀ C) (pa : Params F n P) (L : 𝓛) {T : ℕ} (hT : 1 ≤ T) {𝔮 : Ideal (𝓞 F)}
    (hq : 𝔮 ≠ ⊥) (p : P) : c₀ ^ 2 ≤ cellHeightBound fr pa L T 𝔮 p := by
  have h1 := h.H_ge L
  have h2 := h.gnorm_ge _ (pa.g_unit p)
  have h3 := one_le_absNorm hq
  have h4 : (1 : ℝ) ≤ (T : ℝ) ^ Module.finrank ℚ F := one_le_pow₀ (by exact_mod_cast hT)
  have h0 := h.c₀_pos
  calc c₀ ^ 2 = c₀ * 1 * 1 * c₀ := by ring
    _ ≤ _ := by have := h0.le.trans h1; unfold cellHeightBound; gcongr

theorem Lemma41.decay_bound_key {P : Type} [TopologicalSpace P] {fr : Frames S n 𝓛} {c₀ C : ℝ}
    (h : Lemma41 fr (Module.finrank ℚ F) c₀ C) (pa : Params F n P) (L : 𝓛) {T : ℕ} (hT : IsPrimeToExceptionalSet S T)
    {𝔮 : Ideal (𝓞 F)} (hq : 𝔮 ≠ ⊥) (p : P) (m : ℕ) (y : Fin n → F) :
    archimedeanBracket (fr.c L) (fr.c' L) T (pa.g p) y ^ (-(n * Module.finrank ℚ F + 1 : ℝ)) ≤
      (((c₀ ^ 2)⁻¹ + m * C) * cellHeightBound fr pa L T 𝔮 p) ^ (n * Module.finrank ℚ F + 1) *
      (1 + (m * Ideal.absNorm 𝔮 : ℕ) * ‖(fun i (σ : RPl F) => σ (y i) : Fin n → RPl F → ℝ)‖) ^
        (-(n * Module.finrank ℚ F + 1 : ℝ)) := by
  set d := Module.finrank ℚ F with hd
  have hd1 : 1 ≤ d := finrank_pos'
  have h0 := h.c₀_pos
  have hC := h.one_le_C
  set K := (c₀ ^ 2)⁻¹ + m * C with hK
  set Q := cellHeightBound fr pa L T 𝔮 p with hQ
  have hQ0 : c₀ ^ 2 ≤ Q := h.sq_le_cellHeightBound pa L hT.one_le hq p
  have hQp : 0 < Q := lt_of_lt_of_le (by positivity) hQ0
  set B := archimedeanBracket (fr.c L) (fr.c' L) T (pa.g p) y
  have hB : 1 ≤ B := one_le_bracket _ _ _ _ _
  have hH := h0.le.trans (h.H_ge L)
  have hg := h0.le.trans (h.gnorm_ge _ (pa.g_unit p))
  have h1 : ‖(fun i (σ : RPl F) => σ (y i) : Fin n → RPl F → ℝ)‖ ≤
      C * htH (fr.c L) (fr.c' L) * T * gnorm (pa.g p) * B := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun σ => ?_
    refine (h.abs_realPlace_le_mul_archimedeanBracket_sub_one L hT.one_le (pa.g_unit p) y σ i).trans ?_
    gcongr; linarith
  have hTd : (T : ℝ) ≤ (T : ℝ) ^ d := le_self_pow₀ (by exact_mod_cast hT.one_le) (by omega)
  set X := 1 + ((m * Ideal.absNorm 𝔮 : ℕ) : ℝ) *
      ‖(fun i (σ : RPl F) => σ (y i) : Fin n → RPl F → ℝ)‖ with hX
  have hX0 : 0 < X := by positivity
  have h2 : X ≤ K * Q * B := by
    have h3 : 1 ≤ (c₀ ^ 2)⁻¹ * Q * B := by
      have : 1 ≤ (c₀ ^ 2)⁻¹ * Q := by rw [le_inv_mul_iff₀ (by positivity)]; linarith
      nlinarith
    have h4 : ((m * Ideal.absNorm 𝔮 : ℕ) : ℝ) *
        ‖(fun i (σ : RPl F) => σ (y i) : Fin n → RPl F → ℝ)‖ ≤ m * C * Q * B := by
      calc _ ≤ ((m * Ideal.absNorm 𝔮 : ℕ) : ℝ) *
          (C * htH (fr.c L) (fr.c' L) * T ^ d * gnorm (pa.g p) * B) := by
            refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
            gcongr
        _ = _ := by rw [hQ, cellHeightBound]; push_cast; ring
    rw [hK, hX]; linarith
  have hKQ : 0 < K * Q := by positivity
  have h5 : B ^ (-(n * d + 1 : ℝ)) ≤ (X / (K * Q)) ^ (-(n * d + 1 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by rw [div_le_iff₀ hKQ]; linarith)
      (neg_nonpos.2 (by positivity))
  refine h5.trans (le_of_eq ?_)
  rw [Real.div_rpow hX0.le hKQ.le, Real.rpow_neg hKQ.le, div_inv_eq_mul, mul_comm]
  norm_cast

theorem stCount (h41 : StLemma41) : StCount := by
  intro F _ _ _ S n 𝓛 P _ fr pa Cs hn
  obtain ⟨c₀, C, h⟩ := h41 F S n 𝓛 fr hn
  obtain ⟨m, hm, hclear⟩ := exists_clear S Cs
  set d := Module.finrank ℚ F with hd
  have hd1 : 1 ≤ d := finrank_pos'
  obtain ⟨C₁, hC₁, hsum⟩ := tsum_lattice_le (F := F) (Fin n) (t := n * d + 1) (by simp [hd])
  have h0 := h.c₀_pos
  have hC := h.one_le_C
  set K := (c₀ ^ 2)⁻¹ + m * C with hK
  refine ⟨K ^ (n * d + 1) * C₁ / (c₀ ^ 2) ^ (n * d - 1), fun L T 𝔮 p hT hq => ?_⟩
  set Q := cellHeightBound fr pa L T 𝔮 p with hQ
  have hQ0 : c₀ ^ 2 ≤ Q := h.sq_le_cellHeightBound pa L hT.one_le hq p
  have hQp : 0 < Q := lt_of_lt_of_le (by positivity) hQ0
  have hN := one_le_absNorm hq
  have hm' : 1 ≤ m * Ideal.absNorm 𝔮 := Nat.mul_pos hm (by exact_mod_cast hN)
  obtain ⟨hs, hle⟩ := hsum _ hm'
  obtain ⟨hsum', hle'⟩ := tsum_le_of_inj
    (w := fun y : Fin n → F => (1 + (m * Ideal.absNorm 𝔮 : ℕ) *
      ‖(fun i (σ : RPl F) => σ (y i) : Fin n → RPl F → ℝ)‖) ^ (-(n * d + 1 : ℝ))) hs (fun _ => by positivity)
    (Subtype.val : {y : Fin n → F // (∀ a ∈ 𝔮, ∀ i, (a : F) * y i ∈ SIntegerRing₂ S) ∧
      ∀ v ∈ S, ∀ i, finitePlaceAbs₂ v (y i) ≤ Cs} → _) Subtype.val_injective
    (fun y => archimedeanBracket (fr.c L) (fr.c' L) T (pa.g p) y ^ (-(n * d + 1 : ℝ)))
    (fun y => Real.rpow_nonneg (zero_le_one.trans (one_le_bracket _ _ _ _ _)) _)
    (a := (K * Q) ^ (n * d + 1)) (by positivity) fun y _ => ⟨fun i => by
      obtain ⟨a, ha⟩ := hclear _ (y.2.1 _ (Ideal.absNorm_mem 𝔮) i) fun v hv => by
        rw [finitePlaceAbs₂_mul]
        exact (mul_le_of_le_one_left (finitePlaceAbs₂_nonneg _ _) (finitePlaceAbs₂_int_le_one _ _)).trans (y.2.2 v hv i)
      exact ⟨a, by rw [ha]; simp [mul_assoc]⟩, h.decay_bound_key pa L hT hq p m y.1⟩
  refine ⟨hsum', hle'.trans ?_⟩
  have hnd : 1 ≤ n * d := Nat.mul_pos hn hd1
  have e : Q ^ (2 * n * d) = Q ^ (n * d + 1) * Q ^ (n * d - 1) := by
    rw [← pow_add]; congr 1; rw [mul_assoc]; omega
  calc _ ≤ (K * Q) ^ (n * d + 1) * C₁ := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = K ^ (n * d + 1) * C₁ / (c₀ ^ 2) ^ (n * d - 1) *
        (Q ^ (n * d + 1) * (c₀ ^ 2) ^ (n * d - 1)) := by rw [mul_pow]; field_simp
    _ ≤ _ := by
      rw [e]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hQ0 _) (by positivity)) (by positivity)
end CellEstimates
end
end
