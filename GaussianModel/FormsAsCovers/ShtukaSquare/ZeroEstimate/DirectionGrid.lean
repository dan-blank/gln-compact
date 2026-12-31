import GaussianModel.FormsAsCovers.ShtukaSquare.ZeroEstimate.ShortBases
import GaussianModel.FormsAsCovers.ShtukaSquare.ZeroEstimate.Schwarz

noncomputable section
namespace FormsAsCovers.Blur.Zero
open Finset Function Matrix NumberField Filter Topology
open scoped nonZeroDivisors

variable {F K R ι κ P : Type} [Field F] [NumberField F] [Field K] [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype P]
  {N : ℕ} {T ρ : ℝ}

local notation "m" => Fintype.card ι
local notation "e" => Module.finrank ℚ F

def dir (φ : R →+* K) (t : ι → ι ⊕ Unit → R) (i : ι) : K := φ (wedge t (Pi.single (.inl i) 1)) / φ (wedge t (Pi.single (.inr ()) 1))

theorem isSimple_dir {φ : R →+* K} {t : P → ι → ι ⊕ Unit → R} {M} (inj : Injective t) (few : ∀ j, (Set.range (t · j)).ncard ≤ M)
    (chart : ∀ p, φ (wedge (t p) (Pi.single (.inr ()) 1)) ≠ 0) (sep : ∀ p q j, φ (wedge (t p) (t q j)) = 0 → t q j = t p j) : IsSimple M (dir φ <| t ·) := by
  let form (x : ι ⊕ Unit → R) := (fun i => φ (x (.inl i)), φ (x (.inr ())))
  have val (p x) : (form x).1 ⬝ᵥ dir φ (t p) + (form x).2 = 0 ↔ φ (wedge (t p) x) = 0 := by
    rw [← mul_eq_zero_iff_right (chart p)]
    conv_rhs => rw [pi_eq_sum_univ' x]
    simp [form, dir, dotProduct, add_mul, sum_mul, mul_assoc, chart]
  refine ⟨fun p j => form (t p j), fun q p h => inj <| funext fun j => sep p q j ((val ..).1 ?_), fun j => le_trans ?_ (few j),
    fun p => ⟨?_, fun j => ⟨(val ..).2 (by simp), fun q n => Ne.isUnit fun z => n (congrArg form (sep _ _ _ ((val ..).1 z)))⟩⟩⟩
  · rw [show form (t q j) = _ from congrFun h j, val]; simp
  · rw [Set.range_comp' form (t · j)]; exact Set.ncard_image_le
  · have := chart p
    rw [map_wedge, show φ ∘ Pi.single (M := fun _ : ι ⊕ Unit => R) (.inr ()) 1 = Pi.single (.inr ()) 1 by ext; simp [Pi.single_apply], wedge_last] at this
    exact (isUnit_iff_isUnit_det _).2 this.isUnit

theorem eq_zero_of_norm_lt {x : 𝓞 F} (h : ∀ σ : F →+* ℂ, ‖σ x‖ ≤ ρ) (l : ρ < 1) : x = 0 := by
  have := (natAbs_norm_le h).trans_lt (pow_lt_one₀ ((norm_nonneg _).trans (h Classical.ofNonempty)) l Module.finrank_pos.ne')
  simpa using Nat.cast_lt_one.1 this

theorem eq_zero_of_near {A : (F →+* ℂ) → κ → κ → ℂ} {c : κ → 𝓞 F} (near : ∀ σ a b, ‖A σ a b - if a = b then 1 else 0‖ ≤ ρ) (small : Fintype.card κ * ρ ≤ 1 / 2)
    (lt : 4 * ρ < 1) (h : ∀ σ a, ‖∑ b, A σ a b * σ (c b)‖ ≤ 2 * ρ) (b) : c b = 0 := by
  refine eq_zero_of_norm_lt (fun σ => ?_) lt
  obtain ⟨a, -, max⟩ := exists_max_image univ (‖σ <| c ·‖) ⟨b, mem_univ _⟩
  have := norm_sub_le_of_le (h σ a) (norm_sum_le_of_le univ fun b k => norm_mul_le_of_le (near σ a b) (max b k))
  simp only [sub_mul, sum_sub_distrib, sub_sub_cancel, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul] at this
  nlinarith [max b (mem_univ _), norm_nonneg (σ (c a))]

def label (T : ℝ) (t : ι → ι ⊕ Unit → 𝓞 F) (w : ι ⊕ Unit → 𝓞 F) (π : ι → F) (σ : F →+* ℂ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ :=
  rows (fun j a => σ (t j a) / T) fun a => T ^ m * σ (w a + ∑ j, π j * t j a)

variable {t t' : ι → ι ⊕ Unit → 𝓞 F} {w w' : ι ⊕ Unit → 𝓞 F}

theorem IsShort.eq_of_wedge (h : IsShort T ρ t) (h' : IsShort T ρ t') (one : wedge t w = 1) (small : m * ρ ≤ 1 / 2) (lt : 4 * ρ < 1) {j}
    (z : wedge t (t' j) = 0) : t' j = t j := by
  obtain ⟨c, eq⟩ := vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det (rows t w)).2 (by simp [← wedge_apply, one])) (t' j - t j)
  replace eq : ∑ i, c (.inl i) • t i + c (.inr ()) • w = t' j - t j := by rw [← eq]; funext a; simp [vecMul, dotProduct, rows]
  have last : c (.inr ()) = 0 := by simpa [one, z] using congrArg (wedge t) eq
  rw [last, zero_smul, add_zero] at eq
  have := eq_zero_of_near (F := F) (A := fun σ a b => σ (t b (.inl a)) / T) (c := (c <| .inl ·)) (fun σ a b => by simpa [eq_comm] using h σ b (.inl a)) small lt fun σ a => by
    have := norm_sub_le_of_le (h' σ j (.inl a)) (h σ j (.inl a))
    rw [sub_sub_sub_cancel_right, sub_eq_iff_eq_add.1 eq.symm] at this
    simpa [add_div, sum_div, mul_div_assoc, mul_comm (_ / _), two_mul] using this
  simpa [this, sub_eq_zero] using eq.symm

theorem exists_centre {β : Set (Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ)} (cell : β ∈ 𝓝 1) : ∀ᶠ ρ in 𝓝[>] 0, ∀ {T} {t : ι → ι ⊕ Unit → 𝓞 F} {w}, 0 < T → IsShort T ρ t →
    wedge t w = 1 → wedge t (Pi.single (.inr ()) 1) ≠ 0 ∧ ∃ x : ι → F, ∀ (π : ι → F) (σ : F →+* ℂ), (∀ j, ‖σ (π j - x j)‖ ≤ ρ / T ^ (m + 1)) → label T t w π σ ∈ β := by
  let Δ (A : ι → ι ⊕ Unit → ℂ) := (Matrix.of fun i j => A i (.inl j)).det
  let A₀ (j : ι) (a : ι ⊕ Unit) : ℂ := if .inl j = a then 1 else 0
  let Ψ (p : (ι → ι ⊕ Unit → ℂ) × (ι → ℂ)) := rows p.1 fun a => (Δ p.1)⁻¹ * (if a = .inr () then 1 else 0) + ∑ j, p.2 j * p.1 j a
  have one : Δ A₀ = 1 := by simp only [Δ, A₀, Sum.inl.injEq]; exact det_one
  have cΔ : Continuous Δ := Continuous.matrix_det (continuous_matrix fun _ _ => by simp only [of_apply]; fun_prop)
  have cΨ : ContinuousAt Ψ (A₀, 0) := continuousAt_pi.2 fun i => continuousAt_pi.2 fun a => by
    cases i <;> simp only [Ψ, rows, of_apply, Sum.elim_inl, Sum.elim_inr] <;> fun_prop (disch := simp [one])
  rw [show 1 = Ψ (A₀, 0) by simp only [Ψ, one]; ext (i | i) (j | j) <;> simp [rows, A₀, one_apply]] at cell
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 (((cΔ.fst'.continuousAt (x := (A₀, (0 : ι → ℂ)))).eventually_ne (y := 0) (by simp [one])).and (cΨ cell))
  filter_upwards [Ioo_mem_nhdsGT ε0] with ρ ⟨ρ0, lt⟩ T t w T0 short unit
  have n : (T : ℂ) ≠ 0 := mod_cast T0.ne'
  have near (σ : F →+* ℂ) (c : ι → ℂ) (h : ∀ j, ‖c j‖ ≤ ρ) := @hε (fun j a => σ (t j a) / T, c) <| lt_of_le_of_lt (max_le
    ((dist_pi_le_iff ρ0.le).2 fun j => (dist_pi_le_iff ρ0.le).2 fun a => by rw [dist_eq_norm]; exact short σ j a) ((dist_pi_le_iff ρ0.le).2 (by simpa using h))) lt
  let B : Matrix ι ι F := .of fun i j => t i (.inl j)
  have det (σ : F →+* ℂ) : (Δ fun j a => σ (t j a) / T) = (T : ℂ)⁻¹ ^ m * σ B.det := by
    rw [σ.map_det, ← det_smul]; exact congrArg Matrix.det (by ext; simp [B, div_eq_inv_mul])
  have B0 : B.det ≠ 0 := fun z => (near Classical.ofNonempty 0 (by simp [ρ0.le])).1 (by simp [det, z])
  obtain ⟨x, hx⟩ := vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det B).2 B0.isUnit) fun j => -w (.inl j)
  refine ⟨fun z => B0 ?_, x, fun π σ h => ?_⟩
  · rw [wedge_last] at z
    exact ((algebraMap (𝓞 F) F).map_det (.of fun i j => t i (.inl j))).symm.trans (by rw [z, map_zero])
  obtain ⟨y, hy⟩ : ∃ y : F, algebraMap _ F ∘ w + ∑ j, x j • algebraMap _ F ∘ t j = y • (Pi.single (.inr ()) 1 : ι ⊕ Unit → F) := ⟨w (.inr ()) + ∑ j, x j * t j (.inr ()), by
    ext (i | i)
    · rw [add_comm]; simpa [vecMul, dotProduct, B, eq_neg_iff_add_eq_zero] using congrFun hx i
    · simp⟩
  obtain rfl : y = B.det⁻¹ := eq_inv_of_mul_eq_one_left <| by
    have := congrArg (wedge (algebraMap _ F ∘ t ·)) hy.symm
    simp only [map_add, map_sum, map_smul, ← map_wedge, unit, wedge_self, wedge_last] at this
    exact this.trans (by simp)
  convert (near σ (fun j => T ^ (m + 1) * σ (π j - x j)) fun j => by
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg T0.le]; exact (le_div_iff₀' (by positivity)).1 (h j)).2 using 0
  refine iff_of_eq (congrArg (rows _ · ∈ β) (funext fun a => ?_))
  have : (w a : F) = B.det⁻¹ * (if a = .inr () then 1 else 0) - ∑ j, x j * t j a := eq_sub_of_add_eq (by have := congrFun hy a; cases a <;> simpa using this)
  have c (u v : ℂ) : (T : ℂ) ^ (m + 1) * u * (v / T) = T ^ m * (u * v) := by field_simp; ring
  simp only [det, this, c, ← mul_sum]
  cases a <;> simp [sub_mul, -mul_eq_mul_left_iff] <;> ring

omit [NumberField F] in
theorem exists_last (one : wedge t w = 1) (h : ∀ j a, (N : 𝓞 F) ∣ t j a - base j a) :
    ∃ w, wedge t w = 1 ∧ ∀ a b, (N : 𝓞 F) ∣ rows t w a b - rows base (Pi.single (.inr ()) 1) a b := by
  have unit : wedge t (w - ∑ j, w (.inl j) • t j) = 1 := by simp [one]
  refine ⟨_, unit, Sum.forall.2 ⟨h, fun _ b => ?_⟩⟩
  simp only [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq] at h ⊢
  generalize Ideal.Quotient.mk (Ideal.span {(N : 𝓞 F)}) = φ at h ⊢
  obtain ⟨y, hy⟩ : ∃ y : 𝓞 F ⧸ Ideal.span {(N : 𝓞 F)}, φ ∘ (w - ∑ j, w (.inl j) • t j) = y • (Pi.single (.inr ()) 1 : ι ⊕ Unit → 𝓞 F ⧸ Ideal.span {(N : 𝓞 F)}) :=
    ⟨φ ((w - ∑ j, w (.inl j) • t j) (.inr ())), by funext a; cases a <;> simp [h, base, Pi.single_apply]⟩
  have := congrArg φ unit
  rw [map_wedge, hy, show (φ ∘ t ·) = base by funext j a; simp [h, base, Pi.single_apply], map_smul, wedge_base] at this
  obtain rfl : y = 1 := by simpa using this
  exact (congrFun hy b).trans (by simp [rows, Pi.single_apply])

end FormsAsCovers.Blur.Zero
