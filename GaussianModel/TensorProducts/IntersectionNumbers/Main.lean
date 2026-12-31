import GaussianModel.TensorProducts.IntersectionNumbers.Defs
import GaussianModel.TensorProducts.IntersectionNumbers.Corrections

noncomputable section
namespace GaussianTensorProducts.Number
open Grand Grand.Limit Real Theory Finset Filter Asymptotics ComplexConjugate

variable {I P ι K : Type} {n N : I → ℕ} [Fintype I] [DecidableEq I] {F : ∀ k, GL (Fin (n k)) 𝔸 → ℂ} {A : ∀ k, GaussianFoundations.Ideles.Place ℚ → Fin (n k) → ℂ}
  {ρ v : ℝ} {q : ℕ}

variable (A) in
def eigen (q : ℕ) (a : ∀ k, Fin (n k)) : ℂ := ∏ k, A k (place q) (a k)

theorem trace_eq (q) : trace A q = fun j => ∑ a, eigen A q a ^ j := by ext; simp [trace, eigen, prod_univ_sum, prod_pow]

variable (n) in
abbrev Slot := Fin (count (∀ k, Fin (n k)))

variable (A) in
def total (q : ℕ) (S : Finset ℕ) (t t' : ℝ) (φ ψ : ℝ → ℝ) : ℂ := ∑ j : Slot n, ∑ k : Slot n, conj (coef q (eigen A q) j) * coef q (eigen A q) k *
  ∑ p ∈ S, crossAt (trace A p) p (fun σ => φ (σ - (t + j * log q))) fun σ => ψ (σ - (t' + k * log q))

variable [Setting I n P] {R α β c L Q ω : ι → ℝ} {𝒯 : Theory R P} {S : ι → Finset ℕ} {t : Bool → ι → ℝ} {φ : Bool → ι → ℝ → ℝ}
  {B : Bool → Slot n → ι → P → ℝ} {y x : Bool → Slot n → ι → Cls P}

variable (A) in
def combine (q : ℕ) (y : Slot n → Cls P) : Cls P := ∑ j : Slot n, coef q (eigen A q) j • y j

theorem deg_combine (x y : Slot n → Cls P) : deg (star (combine A q x) * combine A q y) =
    ∑ j : Slot n, ∑ k : Slot n, conj (coef q (eigen A q) j) * coef q (eigen A q) k * deg (star (x j) * y k) := by
  simp only [combine, star_sum, star_smul, sum_mul_sum, smul_mul_smul_comm, map_sum, map_smul]; rfl

variable (𝒯 F ρ q t φ B y) in
structure Sides : Prop where
  bounded (σ) : Bounded R fun i => exp |t σ i|
  around (σ i) : Around (ρ / 2) 0 (φ σ i)
  lip (σ) : Lip R (φ σ)
  applies (σ) (j : Slot n) : letI α i := t σ i + j * log q; Applies 𝒯 F ρ α (fun i s => φ σ i (s - α i)) (B σ j) (fun i => strip ρ (α i)) (y σ j)

theorem Sides.shape (h : Sides F ρ q 𝒯 t φ B y) (σ) (r : ℝ) : Shape R (ρ / 2) (fun i => t σ i + r) fun i s => φ σ i (s - (t σ i + r)) :=
  ⟨bounded_exp (h.bounded σ) 1 |r| fun i => by simpa using abs_add_le .., fun i => (h.around σ i).shift _, (h.lip σ).shift _⟩

variable [Nonempty I]

theorem Forms.poles_of_le {a b} {y y' : ι → Cls P} (f : Forms N 𝒯 F A ρ v) (s : Primes 𝒯 {q | ∀ k, ¬q ∣ N k} S) (mem : ∀ i, q ∈ S i) (bc : Bounded R c)
    (big : ∀ i, exp (|α i| + 1) ≤ c i) (sa : Shape R (ρ / 2) α a) (sb : Shape R (ρ / 2) β b) (le : ∀ i, β i ≤ α i)
    (h : Applies 𝒯 F ρ α a (fun i => zs (S i)) (fun i => trunkStump q (c i)) y) (h' : Applies 𝒯 F ρ β b (fun i => zs (S i)) (fun i => trunkStump q (c i)) y') :
    Negligible R fun i => deg (star (y i) * y' i) - (-2 * (c i)⁻¹ * ((-1) ^ (half n - 1) * v) * log q : ℝ) * polar q (eigen A q) (a i) (b i) := by
  obtain ⟨X, x, h⟩ := h
  obtain ⟨X', x', h'⟩ := h'
  refine ((f.crosses x x' le).trunkStump_mul_trunkStump (f.placed sa.bounded x) (f.placed sb.bounded x') sa sb (s.comp (fun i => i) fun i => singleton_subset_iff.2 (mem i)) bc big s.isOver
    (.of_le fun i p => (abs_of_nonneg (fibreWeight_nonneg ..)).trans_le (primeFibre_le_setFibre (mem i) p)) h h').congr fun i => ?_
  rw [trace_eq, crossAt_eq_polar (sa.around i) (sb.around i) (by linarith [log_two_gt_d9, log_le_log two_pos (Nat.ofNat_le_cast.2 (s.prime i q (mem i)).two_le), f.short]) (le i),
    Complex.ofReal_mul _ (log q), mul_assoc (_ : ℂ)]

variable (h : Sides F ρ q 𝒯 t φ B y) (f : Forms N 𝒯 F A ρ v) (s : Primes 𝒯 {q | ∀ k, ¬q ∣ N k} S)
include h f s

theorem Sides.cross (far : ∀ i, t false i + count (∀ k, Fin (n k)) * log q + 1 < t true i) (w : Bounded R ω) (two : ∀ i, 2 ≤ ω i)
    (band : ∀ σ (j : Slot n), IsBand 𝒯 ρ (fun i => t σ i + j * log q) (B σ j))
    (apart : ∀ j k, NegligibleSize R fun i p => min (deep (S i) (ω i) (B true j i) p) (deep (S i) (ω i) (B false k i) p)) :
    Negligible R fun i => deg (star (combine A q (y true · i)) * combine A q (y false · i)) -
      ((-1) ^ (half n - 1) * v : ℝ) * total A q (S i) (t true i) (t false i) (φ true i) (φ false i) := by
  have key (j k : Slot n) :=
    have lt (i) : 2 * ρ < t true i + j * log q - (t false i + k * log q) := by
      have : (k : ℝ) ≤ count (∀ k, Fin (n k)) := mod_cast k.2.le
      nlinarith [far i, log_natCast_nonneg q, f.short, Nat.cast_nonneg (α := ℝ) j]
    have x := (h.applies true j).choose_spec
    have x' := (h.applies false k).choose_spec
    (Bounded.const (conj (coef q (eigen A q) j) * coef q (eigen A q) k)).mul_negligible <|
      (f.crosses x.1 x'.1 fun i => by linarith [lt i, f.pos]).bands (f.placed (h.shape ..).bounded x.1) (f.placed (h.shape ..).bounded x'.1) (h.shape ..) (h.shape ..)
        lt s w two (band ..) (band ..) (apart j k) x.2 x'.2
  refine (Negligible.sum (s := univ) fun j _ => Negligible.sum (s := univ) fun k _ => key j k).congr fun i => ?_
  rw [deg_combine, total, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by ring

end GaussianTensorProducts.Number
