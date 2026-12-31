import GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.ExactRows
import GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.Interpolation
import GaussianModel.FormsAsCovers.ShtukaSquare.Different.Towers
import GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.ExteriorProduct
import GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.SingleDegree

set_option maxHeartbeats 800000
noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Fixed
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True Letters
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal
variable {K F : Type} [OpField K] [OpField F] [Consts K F] {δ ε : ℝ}

omit [Consts K F] in
theorem exists_dvd (a b : F) : ∃ y, y ∣ a ∧ y ∣ b ∧ ‖y‖ ≤ ‖a‖ + ‖b‖ :=
  letI : Consts F F := ⟨.id _⟩
  (exists_ideal_sup F a b).imp fun _ h => ⟨h.1 dvd_rfl, h.2.1 dvd_rfl, h.2.2⟩

theorem exists_knot_of_pads [HasPoints K F] {v C : ℝ} (δ0 : 0 < δ) (v0 : 0 < v) (C0 : 0 < C) : ∃ θ > 0, ∀ (s : F) (A B : Set F) (κ : ℕ), 0 < κ → A.Finite → B.Finite →
    excess K κ (tens {s} A) (od '' B) < θ → Close K θ (κ * C) (od '' B) ∅ → 1 - δ / 2 ≤ excess K (κ * v) (od '' A) ∅ →
      ∃ d : Knot (emb K F).toRingHom δ (ev s), (∀ i, d.α i ∈ od '' insert 0 A ∧ d.β i ∈ od '' insert 0 B) ∧ (∀ k, d.s₀ k ∈ range ev) ∧
        ∀ k i, d.a k i ∈ range od ∧ d.b k i ∈ range od := by
  obtain ⟨m, m0, hm⟩ : ∃ m > 0, m * δ = 2 * (C + 1) := ⟨2 * (C + 1) / δ, by positivity, by field_simp⟩
  obtain ⟨θ, θ0, lt⟩ := exists_between (show 0 < min (min 1 (δ / 4)) (δ / 2 * v / (2 * m + 3)) by positivity)
  rw [lt_min_iff, lt_min_iff, lt_div_iff₀ (c := 2 * m + 3) (by positivity)] at lt
  refine ⟨θ, θ0, fun s A B κ κ0 fA fB near ⟨_, y₂, l₂, few⟩ rich => ?_⟩
  obtain ⟨Ω, U, p, hp⟩ := HasPoints.points (K := K) (F := F)
  obtain ⟨φ, hφ, hc⟩ := hp.exists_hom (.id K)
  have rep (J) (f : F) : Variety.Rep (fun ω => move J (p ω f)) (φ (move J f)) := by
    obtain ⟨S, -, c, o⟩ := (lies_prod.2 ⟨(hφ f).fst, Nominal.lies f⟩).exists_countable
    have := c.to_subtype
    obtain ⟨g, e⟩ : ∃ g : Sym, ∀ x : S, g x = J x := GaussianFoundations.Site.exists_perm (by simp)
    rw [Subtype.forall] at e; rw [lies_prod] at o
    rw [move_eq J o.2 e, map_smul]
    convert (hφ f).smul g using 1
    exact funext fun ω => move_eq J (o.1.apply ω) e
  have this (f : F) : ∃ x, Variety.Rep x (φ f) ∧ (f ∈ range od → ∀ ω, x ω ∈ range od) := by
    by_cases o : f ∈ range od
    · obtain ⟨f, rfl⟩ := o; exact ⟨_, rep odd f, fun _ _ => ⟨_, rfl⟩⟩
    exact ⟨_, hφ f, o.elim⟩
  choose r hr or using this
  have Λ1 : (1 : ℝ) ≤ κ := Nat.one_le_cast.2 κ0
  have Λ0 : (0 : ℝ) < κ := by linarith
  obtain ⟨y₁, r₁, p₁, near, l₁⟩ := exists_of_excess_lt near
  obtain ⟨y, i₁, i₂, l⟩ := exists_ideal_sup K y₁ y₂
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, m * κ < n ∧ n ≤ m * κ + κ :=
    ⟨⌊m * κ⌋₊ + 1, mod_cast Nat.lt_floor_add_one _, by push_cast; exact add_le_add (Nat.floor_le (by positivity)) Λ1⟩
  have := norm_nonneg y₁
  rw [tens_single] at near
  obtain ⟨d, ω, mem, es, ea⟩ := exists_knot (δ := δ) (θ := 2 * θ) (y := y) (z := κ * θ) (c := κ * C) (Λ := κ * v) (n := n) (s := ev s) hc hr (rep even s) (fA.image od) (fB.image od)
    (by positivity) (by positivity) (by positivity) (by linarith) ((Rk.anti_right (sup_le_sup_left i₁ _)).trans (near.trans (by gcongr; linarith)))
    ((Rk.anti_right (by simpa using i₂)).trans few) (by nlinarith [mul_lt_mul_of_pos_right lo δ0, mul_le_mul_of_nonneg_left lt.1.2.le n.cast_nonneg, lt.1.1]) (by
      have : (κ * θ + n * (2 * θ)) / (κ * v) ≤ δ / 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith [mul_lt_mul_of_pos_left lt.2 Λ0]
      linarith)
  replace mem (i) : d.α i ∈ od '' insert 0 A ∧ d.β i ∈ od '' insert 0 B := by simpa only [image_insert_eq, map_zero] using mem i
  exact ⟨d, mem, fun k => ⟨_, (es k).symm⟩, fun k i => ⟨(ea k i).1 ▸ or _ (image_subset_range _ _ (mem i).1) _, (ea k i).2 ▸ or _ (image_subset_range _ _ (mem i).2) _⟩⟩

def zone : Set Site := odd '' range even

variable {R : Type} [Sections R]

structure PointValueData (s : R) (D w : ℚ) (δ : ℝ) where
  {ι κ : Type}
  [fintype : Fintype ι]
  [points : Fintype κ]
  (α β err x : ι → R)
  (s₀ u : κ → R)
  (a b : κ → ι → R)
  mem (i : ι) : α i ∈ sec R w ∧ β i ∈ sec R (D + w : ℚ) ∧ err i ∈ sec R (D + w : ℚ) ∧ x i ∈ consts R
  mem' (k : κ) : s₀ k ∈ consts R ∧ u k ∈ sec R (D + w : ℚ) ∧ ∀ i, a k i ∈ consts R ∧ b k i ∈ consts R
  inside (k : κ) : Lies zone (s₀ k)
  outside (i : ι) : Lies zoneᶜ (α i) ∧ Lies zoneᶜ (β i) ∧ ∀ k, Lies zoneᶜ (a k i) ∧ Lies zoneᶜ (b k i)
  eq (i : ι) : s * α i - β i = err i + ∑ k, u k * (s₀ k * a k i - b k i)
  small : ∃ y : R, ‖y‖ ≤ δ ∧ ∀ i, y ∣ err i
  zero (k : κ) : ∑ i, (s₀ k * a k i - b k i) * x i = 0
  large : 1 - δ ≤ ‖∑ i, α i * x i‖

attribute [instance] PointValueData.fintype PointValueData.points

variable {d : ℕ} [NeZero d] (X : Polarised K Unit d)

end FormsAsCovers.Blur.ModuleRanks.Fixed
