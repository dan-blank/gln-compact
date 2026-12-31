import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.InvertibleBundles.Defs
import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.InvertibleBundles.WidthAdditivity

namespace SteinbergRankThree.Picard.Modules.Inverse

open GaussianFoundations GaussianFoundations.Galois Maass Hodge Variety Family Pads Filter Topology Finset

def multiples : Filter ℕ where
  sets := {T | ∃ N > 0, ∀ m > 0, N * m ∈ T}
  univ_sets := ⟨1, by simp⟩
  sets_of_superset h s := h.imp fun _ h => ⟨h.1, fun m p => s (h.2 m p)⟩
  inter_sets := fun ⟨N, p, h⟩ ⟨M, q, k⟩ => ⟨N * M, by positivity, fun m z =>
    ⟨mul_assoc N M m ▸ h _ (by positivity), by rw [mul_comm N, mul_assoc]; exact k _ (by positivity)⟩⟩

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {w b η γ δ Λ : ℝ} {j k t : ℕ}

variable [Complete Ω] {X Z q : Sys Ω}

variable [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) [v.Pointed]

def HasFewFunctions₂ (γ w : ℝ) (X : Sys Ω) : Prop :=
  ∀ᶠ p in v.variety.pads (γ ^ 2 / 2 * w), (p.1 * X).hull v.variety.const (p.2 * w ^ 2 * (3 / 2)) ≤ p.2 * w ^ 2 * (1 + 5 * γ)

def Cert (k : ℕ) (q : Sys Ω) (w : ℕ) (Z : Sys Ω) : Prop := ∃ R : Sys Ω, R.Over v.variety.const v.variety.field ∧ ∀ r ∈ Ioc 0 k,
  Sys.Incl v.variety.const (r : ℝ)⁻¹ (q ^ w) R ∧ Sys.Incl v.variety.const (r : ℝ)⁻¹ Z R ∧
    ∀ s ∈ Ioc 0 k, HasFewFunctions₂ v (r : ℝ)⁻¹ (w + w / s) (R * q ^ ⌈(w / s : ℝ)⌉₊)

variable {v} {𝓕 : Family v.variety} {N R : ℕ → Sys Ω}

theorem Cert.mono (h : Cert v k q t Z) (l : j ≤ k) : Cert v j q t Z := h.imp (by grind)

theorem Even.eventually_hasFewFunctions (n : Even 𝓕 N 1) (r : 𝓕.Rational R) (b0 : 0 < b) (γ0 : 0 < γ) (γ1 : γ ≤ 1)
    (full : (1 - γ ^ 2 / 8) ^ 2 * b ^ 2 ≤ 𝓕.hull R ((1 - γ ^ 2 / 8) ^ 2 * b ^ 2)) (le : 𝓕.inter N R ≤ (1 + γ ^ 2 / 8) * b) :
    ∀ᶠ n in 𝓕.𝒰, HasFewFunctions₂ v γ (b * 𝓕.unit n) (R n) := by
  have s : γ ^ 2 ≤ 1 := pow_le_one₀ γ0.le γ1
  have w : 0 < γ ^ 2 / 2 * b := by positivity
  rw [← mul_pow] at full
  filter_upwards [eventually_term_le n.rational (by simpa using n.vol_eq) r (mul_pos (by linarith) b0) γ0 γ1 w full (by nlinarith)
    ((pads_stack 𝓕 _).mono fun _ h => (even_of_stack h).good n w), r.over] with i h r
  rw [HasFewFunctions₂, ← mul_assoc]
  filter_upwards [h, 𝓕.pad_over w i] with p h o
  have z := mul_pos o.2 (pow_pos (𝓕.unit_pos i) 2)
  have lo : 3 / 4 ≤ (1 - γ ^ 2 / 8) ^ 2 := by nlinarith
  have hi : (1 - γ ^ 2 / 8) ^ 2 ≤ 1 := by nlinarith
  have := ((isHull_term (i := (i, p)) r.source o).mono (Λ := 3 / 2 * b ^ 2) (by positivity) (by linear_combination 2 * b ^ 2 * lo)).trans h
  grw [mul_pow, hi, Family.term, div_le_iff₀ z] at this
  convert this using 1 <;> ring_nf

namespace Thinning

variable (T : Thinning v 1)

theorem even_ceil (𝓕 : Family v.variety) (z : 0 ≤ b) : Even 𝓕 (fun n => T.q n ^ ⌈b * 𝓕.unit n⌉₊) b := by
  simpa using T.even ((tendsto_nat_ceil_mul_div_atTop z).comp 𝓕.large)

theorem eventually_stack_roofs_of_isRoof {m : ℕ → ℕ} {A i} (h : Roofs 𝓕 (fun n => T.q n ^ m n) A i γ) (unit : ∀ n, 𝓕.unit n = m n) (A0 : 0 < A) (le : i ≤ A)
    (near : (1 - γ) * A ≤ i) (γ0 : 0 < γ) (γ1 : 16 * γ ≤ (k : ℝ)⁻¹ ^ 2) :
    ∀ᶠ n in 𝓕.𝒰, ∀ Z, Stack v Z (A * 𝓕.unit n) 1 → Cert v k (T.q n) (A * m n) Z := eventually_forall_of_seq fun L l => by
  have e : Even 𝓕 (fun n => T.q n ^ m n) 1 := by simpa [unit] using T.even_ceil 𝓕 zero_le_one
  obtain ⟨R, Y, σ, r, y, f, sub, big, degree⟩ := h L l
  replace l := even_of_stack l
  have incl := f.incl.trans (incl_mul R (e.rational.over.pow (A - i)))
  have r' := r.mul (e.rational.pow (A - i))
  have small {a} (m : a ∈ Ioc 0 k) : 16 * γ ≤ (a : ℝ)⁻¹ ^ 2 := by obtain ⟨_, _⟩ := mem_Ioc.1 m; exact γ1.trans (by gcongr)
  have (a) (x : a ∈ Ioc 0 k) (s) (_ : s ∈ Ioc 0 k) := have q := T.even_ceil 𝓕 (b := A / s) (by positivity)
    e.eventually_hasFewFunctions (b := A + A / s) (γ := (a : ℝ)⁻¹) (r'.mul q.rational) (by positivity) (by simp_all) a.cast_inv_le_one
      (le_trans (by
        have : (a : ℝ)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) a.cast_inv_le_one
        rw [(l.mul q).hull_eq (by positivity) (by positivity)]
        exact le_min (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [small x])) le_rfl)
        (((incl.covers l.rational.over r'.over).mul_right q.rational.over).hull_le (r'.mul q.rational).over (l.mul q).rational.over (by positivity))) (by
        rw [inter_mul e.rational r' q.rational, inter_mul e.rational r (e.pow _).rational, q.inter_eq e (by positivity),
          (e.pow _).inter_eq e (by positivity), Nat.cast_sub le]
        have : (0 : ℝ) ≤ (a : ℝ)⁻¹ ^ 2 * (A / s) := by positivity
        linear_combination degree + near + (A / 8 : ℝ) * small x + this / 8)
  simp only [← eventually_all_finset] at this
  filter_upwards [this, r.over, r'.over, y, incl γ γ0, sub.sub, sub.share.eventually_const_le (u := 1 - 2 * γ) (by linarith)] with n few r r' y incl sub share
  refine ⟨_, r', fun a x => ?_⟩
  have s := (small x).trans (pow_le_of_le_one (by positivity) a.cast_inv_le_one two_ne_zero)
  refine ⟨?_, incl.mono (by linarith), fun s z => by convert few a x s z using 1 <;> simp only [Pi.mul_apply, unit, Nat.cast_mul] <;> ring_nf⟩
  have : Sys.Incl v.variety.const (2 * γ) (Y n * (T.q n ^ m n) ^ i) (R n) := by
    obtain ⟨C, N, A, -, l, e, e'⟩ := sub
    rw [le_div_iff₀ r.pos] at share
    simp only [Pi.mul_apply, Pi.pow_apply] at e share
    simp only [← e, ← e', Sys.rank_sys] at share ⊢
    exact Sys.incl_sys l (by have := exc_nonneg N A; rw [dist_self]; positivity) (by linarith)
  rw [pow_mul', ← pow_mul_pow_sub _ le]
  exact (((Sys.incl_mul v.variety.polarised_const_rich v.variety.swaps _ y).trans (mul_comm (Y n) _ ▸ this) le_rfl).mono (by linarith)).mul_right _

theorem eventually_roofs_thin_products (k0 : 0 < k) {N : ℕ → ℕ} (p : ∀ n, 0 < N n) : ∀ᶠ n in hyperfilter ℕ, ∃ m : ℕ+, ∀ j ∈ Ioc 0 k,
    ∀ Z, Stack v Z (j * (N n * m : ℕ)) 1 → Cert v k (T.q n) (j * (N n * m)) Z := by
  let 𝓕 := ofUnit v.variety (fun n => (N n * (n + 1) : ℕ)) (fun n => by have := p n; positivity)
    (tendsto_natCast_atTop_iff.2 (tendsto_atTop_mono (fun n => n.le_succ.trans (Nat.le_mul_of_pos_left _ (p n))) tendsto_id))
  have unit (n) : 𝓕.unit n = (N n * (n + 1) : ℕ) := rfl
  have e := T.even_ceil 𝓕 zero_le_one
  simp only [one_mul, unit, Nat.ceil_natCast] at e
  have γ0 : 0 < (k : ℝ)⁻¹ ^ 2 / 16 := by positivity
  obtain ⟨a, ⟨A, i, A0, le, near, h⟩, a0⟩ := ((e.frequently_roofs γ0
    (by linarith [pow_le_one₀ (n := 2) (by positivity) (k.cast_inv_le_one (α := ℝ))])).and_eventually slow_pos).exists
  obtain ⟨f, t, h⟩ := h
  obtain ⟨b, b0, large, small⟩ := (slow_pos.and (slow_tendsto.and (slow_le ((Nat.tendsto_div_const_atTop k0.ne').comp t)))).exists
  have (j) (m : j ∈ Ioc 0 k) := have j0 := (mem_Ioc.1 m).1
    have z (n) : 0 < b n * j := mul_pos (b0 n) j0
    T.eventually_stack_roofs_of_isRoof (𝓕 := (𝓕.scale a).scale (b · * j)) (k := k) (m := fun n => N n * (n + 1) * a n * (b n * j))
      (by simpa only [← pow_mul] using h (b · * j) z (large.atTop_mul_const' j0) (small.mono fun n l =>
        (Nat.mul_le_mul l (mem_Ioc.1 m).2).trans (Nat.div_mul_le_self ..)) |> Set.mem_ofPred.1)
      (fun n => by rw [unit_scale _ z, unit_scale _ a0, unit]; norm_cast) A0 le near γ0 (by linarith)
  filter_upwards [(eventually_all_finset _).2 this] with n h
  refine ⟨⟨A * (n + 1) * a n * b n, by have := a0 n; have := b0 n; positivity⟩, fun j m => ?_⟩
  have := h j m
  rw [unit_scale _ fun n => mul_pos (b0 n) (mem_Ioc.1 m).1, unit_scale _ a0, unit] at this
  convert this using 3 <;> simp only [PNat.mk_coe] <;> push_cast <;> ring

end Thinning

end SteinbergRankThree.Picard.Modules.Inverse
