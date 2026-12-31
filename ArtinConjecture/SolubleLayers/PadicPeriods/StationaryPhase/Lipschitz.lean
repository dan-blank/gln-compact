import ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Operators

open Filter Topology
open scoped Matrix
set_option linter.unusedSectionVars false

namespace ArtinSoluble.P.Phase.LT
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {T : Type} [NormedField T] [CharP T p] [PerfectRing T p] [IsUltrametricDist T]
  {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] {L : LT p T f κ} {d : Type} [Fintype d] [DecidableEq d]
  {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] {τ : Teich p T R}
  {F G : (d → L.X) → R} {ρ : d → T} {g : Matrix d d (WittVector p κ)} {b : d → WittVector p κ}
  {t : Idx p d → R} {U U' : Set (d → L.X)}

variable (L τ) in
def Lip (U : Set (d → L.X)) (F : (d → L.X) → R) : Prop :=
  ∃ M r : ℝ, 0 < r ∧ ∀ k : ℕ, ∀ x ∈ U, ∀ y ∈ U, (∀ i, ‖x i - y i‖ ≤ r ^ p ^ (f * k)) → ‖F x - F y‖ ≤ M * τ.ε ^ k

theorem Lip.const (r : R) : L.Lip τ U fun _ => r := ⟨0, 1, by simp⟩

theorem Lip.mul (hF : L.Lip τ U F) (hG : L.Lip τ U G) (bF : ∃ M, ∀ x ∈ U, ‖F x‖ ≤ M) (bG : ∃ M, ∀ x ∈ U, ‖G x‖ ≤ M) :
    L.Lip τ U fun x => F x * G x := by
  obtain ⟨⟨M, r, hr, h⟩, M', r', hr', h'⟩ := And.intro hF hG
  obtain ⟨⟨A, a⟩, A', a'⟩ := And.intro bF bG
  refine ⟨A * M' + A' * M, min r r', lt_min hr hr', fun k x hx y hy H => ?_⟩
  rw [show F x * G x - F y * G y = F x * (G x - G y) + G y * (F x - F y) by ring, add_mul, mul_assoc, mul_assoc]
  exact norm_add_le_of_le (norm_mul_le_of_le (a x hx) (h' k x hx y hy fun i => (H i).trans (by gcongr; simp)))
    (norm_mul_le_of_le (a' y hy) (h k x hx y hy fun i => (H i).trans (by gcongr; simp)))

theorem lin_sub_le (a : d → WittVector p κ) (z : L.X) {x y : d → L.X} {r : ℝ} (h0 : 0 ≤ r) (h : ∀ i, ‖x i - y i‖ ≤ r) :
    ‖∑ j, a j • x j + z - (∑ j, a j • y j + z)‖ ≤ r := by
  simp only [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, ← smul_sub]
  exact norm_sum_le_of_le_ultrametric h0 fun i _ => (L.norm_smul _ _).trans (h i)

theorem Lip.comp (hF : L.Lip τ U' F) (hm : Set.MapsTo (L.aff g b) U U') : L.Lip τ U fun x => F (L.aff g b x) :=
  let ⟨M, r, hr, h⟩ := hF
  ⟨M, r, hr, fun k _ hx _ hy H => h k _ (hm hx) _ (hm hy) fun _ => lin_sub_le _ _ (by positivity) H⟩

variable (L) in
theorem E_small (k : ℕ) {r : ℝ} (hr : ‖L.ξ‖ ^ (4 / 5 : ℝ) ≤ r) {x : L.X} (h : ‖x‖ ≤ r ^ p ^ (f * k)) :
    ‖L.E x - 1‖ ≤ r ^ p ^ k := by
  obtain ⟨y, rfl⟩ := L.div k x
  rw [norm_ppow] at h
  rw [E_ppow, ← map_one (frobeniusZPow p k), ← map_sub, frobeniusIterate_natCast, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((L.E_le y).trans (max_le hr
    (le_of_pow_le_pow_left₀ (pow_ne_zero _ hp.1.ne_zero) (le_trans (by positivity) hr) h))) _

theorem small_pow {r c : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (hc : 0 < c) : ∀ᶠ n : ℕ in atTop, r ^ p ^ n < c :=
  ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp (tendsto_pow_atTop_atTop_of_one_lt hp.1.one_lt)).eventually (gt_mem_nhds hc)

theorem Lip.E (a : d → WittVector p κ) (z : L.X) : L.Lip τ U fun x => τ.tm (L.E (∑ j, a j • x j + z)) := by
  obtain ⟨c, hc, H⟩ := τ.cont
  have := L.ξ_pos
  obtain ⟨n, hn⟩ := (small_pow (p := p) (r := ‖L.ξ‖ ^ (4 / 5 : ℝ)) (by positivity)
    (Real.rpow_lt_one this.le (L.norm_lt _) (by norm_num)) hc).exists
  refine ⟨1, (‖L.ξ‖ ^ (4 / 5 : ℝ)) ^ p ^ (f * n), by positivity, fun k x _ y _ h => ?_⟩
  have h1 := lin_sub_le a z (by positivity) h
  rw [← pow_mul, ← pow_add, ← mul_add] at h1
  rw [one_mul]
  refine H k _ _ (by simp) (by simp) ?_
  have e (u v) : L.E u - L.E v = L.E v * (L.E (u - v) - 1) := by rw [mul_sub, ← AddChar.map_add_eq_mul]; simp
  rw [e]
  refine nmul (by simp) ((L.E_small _ le_rfl h1).trans ?_)
  rw [pow_add, pow_mul]; gcongr

theorem exists_near (L : LT p T f κ) {r : ℝ} (h0 : 0 ≤ r) (h : r < 1) : ∃ s : T, r < ‖s‖ ∧ ‖s‖ < 1 := by
  obtain ⟨n, hn⟩ := (small_pow (p := p) h0 h L.ξ_pos).exists
  obtain ⟨s, hs⟩ := (frobeniusZPow p n).surjective (L.c L.ξ)
  have e : ‖s‖ ^ p ^ n = ‖L.ξ‖ := by rw [← norm_pow, ← frobeniusIterate_natCast, hs, norm_c]
  exact ⟨s, lt_of_pow_lt_pow_left₀ _ (norm_nonneg _) (e ▸ hn),
    lt_of_pow_lt_pow_left₀ (p ^ n) zero_le_one (by simpa [e] using L.norm_lt _)⟩

open Classical in
def _root_.ArtinSoluble.P.Phase.lev (a : IntAwayPrime p) : ℕ := Nat.find (a.2 : ∃ (n : ℕ) (m : ℤ), (a : ℚ) * p ^ n = m)

open Classical in
theorem lev_le {a : IntAwayPrime p} {n : ℕ} : lev a ≤ n ↔ ∃ m : ℤ, (a : ℚ) * p ^ n = m := by
  refine ⟨fun h => ?_, fun h => Nat.find_le h⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (a : ℚ) * p ^ lev a = m := Nat.find_spec (a.2 : ∃ (n : ℕ) (m : ℤ), (a : ℚ) * p ^ n = m)
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  exact ⟨m * p ^ k, by push_cast; rw [← hm]; ring⟩

theorem lev_le' {a : IntAwayPrime p} {n : ℕ} : lev a ≤ n ↔ ∃ m : ℤ, (a : ℚ) = m * p ^ (-n : ℤ) := by
  simp [lev_le, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero n (pQ (p := p)))]

variable [CompleteSpace R]

end
end ArtinSoluble.P.Phase.LT
