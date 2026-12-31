import GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.Ideals

noncomputable section
namespace FormsAsCovers.Blur.Image
open GaussianFoundations.Laurent QuaternionForms Filter
open Gens (all map_union mul_subset mul_mono subset_map)
open scoped ENNReal NNReal

variable {R 𝔾 ℒ J : Type} [OpField R] [Group 𝔾] [Preorder ℒ] [Fintype J] {𝒮 : ℝ × ℝ → AddSubgroup R}

def onSide (y : Bool) (g : 𝔾) : 𝔾 × 𝔾 := cond y (g, 1) (1, g)

variable (𝔾 ℒ) in
structure Levels (B : Space₂ 𝒮) where
  cell : ℒ → Subgroup 𝔾
  index : ℒ → ℕ
  act : 𝔾 × 𝔾 →* RingAut R
  respects (g : 𝔾 × 𝔾) : B.Respects ⊥ (act g)
  one_mem : 1 ∈ 𝒮 0
  mul_mem {D D' : ℝ × ℝ} {s s' : R} : s ∈ 𝒮 D → s' ∈ 𝒮 D' → s * s' ∈ 𝒮 (D + D')

namespace Levels
variable {B N : Space₂ 𝒮} (𝓛 : Levels 𝔾 ℒ B)

structure IsLocal (𝔞 : ℒ → Gens R) : Prop where
  subset (l : ℒ) : 𝔞 l ⊆ all 𝒮
  mono : Monotone 𝔞
  stable (y : Bool) {l : ℒ} {c : 𝔾} : c ∈ 𝓛.cell l → (𝔞 l).map (𝓛.act (onSide y c)) ⊆ 𝔞 l

structure IsRing (𝔫 : ℒ → Gens R) (D : ℝ × ℝ) : Prop extends 𝓛.IsLocal 𝔫 where
  split (y : Bool) {l l' : ℒ} : l ≤ l' → ∃ (k : ℕ) (c : Fin (k + 1) → 𝓛.cell l), 𝓛.index l' = 𝓛.index l * (k + 1) ∧
    B.G (⨅ i, B.ideal B.Γ ((𝔫 l').map (𝓛.act (onSide y (c i).1))) D) (B.ideal B.Γ (𝔫 l) D) = 0
  finite : ∃ L : ℝ≥0, ∀ l, 𝓛.index l * B.G (B.Γ D) (B.ideal B.Γ (𝔫 l) D) ≤ L
  conj (g : 𝔾) (l₀ : ℒ) : ∀ᶠ l in atTop, ∃ l' ≥ l₀, 𝓛.index l' = 𝓛.index l ∧ (𝔫 l').map (𝓛.act (g, g)) = 𝔫 l

structure IsFree (y : Bool) (N : Space₂ 𝒮) (Z : ℝ × ℝ → Submodule N.Λ N.Amb) (m : ℝ≥0) : Prop extends N.IsSub Z where
  respects (c : 𝔾) : N.Respects Z (𝓛.act (onSide y c))
  below (g : 𝔾) : (N.twist _ (𝓛.respects (g, g)).mem).Below B m

variable {𝓛} {𝔞 𝔫 : ℒ → Gens R} {Gen Rel 𝒦 : J → ℒ → Gens R} {l l' : ℒ} {D : ℝ × ℝ} {Z : ℝ × ℝ → Submodule N.Λ N.Amb} {m : ℝ≥0} {y : Bool}

section
omit [Preorder ℒ]

theorem IsFree.self (h : 𝓛.IsFree y N Z m) : N.Below B m := by
  have this {φ : RingAut R} (k) (e : φ = 1) (b : (N.twist φ k).Below B m) : N.Below B m := by subst e; exact b
  exact this _ (map_one 𝓛.act) (h.below 1)

theorem IsFree.twist (h : 𝓛.IsFree y N Z m) (g : 𝔾) : 𝓛.IsFree y (N.twist _ (𝓛.respects (g, g)).mem) Z m where
  le := h.le
  smul_mem {D _ s _} k := h.smul_mem ((𝓛.respects (g, g)).mem ⟨(D, s), k, rfl⟩)
  respects c := ⟨(𝓛.respects _).mem, fun D a b => by
    have := (h.respects (g * c * g⁻¹)).len D ((𝓛.respects (g, g)).subset a) ((𝓛.respects (g, g)).subset b)
    simp only [Gens.map_map, ← map_mul, show onSide y (g * c * g⁻¹) * (g, g) = (g, g) * onSide y c by cases y <;> simp [onSide]] at this
    simp only [map_mul, ← Gens.map_map] at this
    have e (𝔞 𝔠) := congrArg₂ (fun X Y : Submodule N.Λ N.Amb => N.G (X ⊔ Y) ⊥) (N.ideal_twist (𝓛.respects (g, g)).mem N.Γ 𝔞 D)
      (N.ideal_twist (𝓛.respects (g, g)).mem Z 𝔠 D)
    exact (e _ _).trans (this.trans (e _ _).symm)⟩
  below g' := by
    have this {φ : RingAut R} (k) (e : φ = 𝓛.act (g, g) * 𝓛.act (g', g')) (b : (N.twist φ k).Below B m) :
      ((N.twist _ (𝓛.respects (g, g)).mem).twist _ (𝓛.respects (g', g')).mem).Below B m := by subst e; exact b
    exact this _ (map_mul 𝓛.act (g, g) (g', g')) (h.below (g * g'))

end

theorem IsLocal.back (h : 𝓛.IsLocal 𝔞) (le : l ≤ l') (y) (c : 𝓛.cell l) : (𝔞 l).map (𝓛.act (onSide y c.1))⁻¹ ⊆ 𝔞 l' := by
  rw [← map_inv, show (onSide y c.1)⁻¹ = onSide y c.1⁻¹ by cases y <;> simp [onSide]]; exact (h.stable y (inv_mem c.2)).trans (h.mono le)

theorem IsLocal.union (h : 𝓛.IsLocal 𝔞) (k : 𝓛.IsLocal 𝔫) : 𝓛.IsLocal fun l => 𝔞 l ∪ 𝔫 l :=
  ⟨fun l => Set.union_subset (h.subset l) (k.subset l), h.mono.union k.mono, fun y _ _ m => map_union.trans_subset (Set.union_subset_union (h.stable y m) (k.stable y m))⟩

theorem exists_step_le {ℓ : ℕ → ℝ≥0∞} {n : ℕ} {δ : ℝ≥0} (h : ℓ (n + 1) ≤ ℓ 0 + (n + 1) * δ) : ∃ k ≤ n, ℓ (k + 1) ≤ ℓ k + δ := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simpa using h⟩
  | succ n i =>
    refine (le_total (ℓ (n + 1)) _).elim (fun h => (i h).imp fun _ h => ⟨by omega, h.2⟩) fun k => ⟨n + 1, le_rfl, h.trans ?_⟩
    grw [← k]; exact le_of_eq (by push_cast; ring)

variable (ring : 𝓛.IsRing 𝔫 D) (gen : ∀ j, 𝓛.IsLocal (Gen j)) (rel : ∀ j, 𝓛.IsLocal (Rel j)) (sub : ∀ j l, 𝔫 l ⊆ Rel j l)
include ring gen rel sub

theorem refine (le : l ≤ l') {F : J → Gens R} (f : ∀ j, F j ⊆ all 𝒮) (y) :
    let val l (F : J → Gens R) := 𝓛.index l * ∑ j, B.excess (Rel j l ∪ (Gen j l).mul (F j)) (𝔫 l) D
    let F' (c : 𝓛.cell l) j := (F j).map (𝓛.act (onSide y c.1))⁻¹
    (∃ c, val l F ≤ val l' (F' c)) ∧ ∀ {N Z m}, 𝓛.IsFree y N Z m → ∃ c, 𝓛.index l' * ∑ j, N.image Z ((Gen j l').mul (F' c j)) (Rel j l') (Gen j l') D + m * val l F ≤
      𝓛.index l * ∑ j, N.image Z ((Gen j l).mul (F j)) (Rel j l) ((Gen j l).mul (F j)) D + m * val l' (F' c) := by
  intro val F'
  obtain ⟨k, c, index, inj⟩ := ring.split y le
  let φ (i) := 𝓛.act (onSide y (c i).1)
  let A (j i) : Gens R := Rel j l' ∪ (Gen j l').mul (F' (c i) j)
  have keep (i) : B.Respects ⊥ (φ i) := 𝓛.respects _
  have mult (j i) : F' (c i) j ⊆ all 𝒮 := by simp only [F', ← map_inv]; exact (𝓛.respects _).subset (f j)
  have secs (j i) : A j i ⊆ all 𝒮 := Set.union_subset ((rel j).subset _) (mul_subset 𝓛.mul_mem ((gen j).subset _) (mult j i))
  have up (j i) : Rel j l ∪ (Gen j l).mul (F j) ⊆ (A j i).map (φ i) := subset_map <| by
    rw [map_union, Gens.map_mul]; exact Set.union_subset_union ((rel j).back le ..) (mul_mono ((gen j).back le ..) subset_rfl)
  let γ (j) := B.gap (Rel j l ∪ (Gen j l).mul (F j)) (fun i => (A j i).map (φ i)) (fun i => (𝔫 l').map (φ i)) D
  have mean {a : J → ℝ≥0∞} {b : J → Fin (k + 1) → ℝ≥0∞} (h : ∀ j, a j = ∑ i, b j i) : ∑ _ : Fin (k + 1), 𝓛.index l * ∑ j, a j = ∑ i, 𝓛.index l' * ∑ j, b j i := by
    rw [← Finset.mul_sum _ _ (𝓛.index l' : ℝ≥0∞), Finset.sum_comm, index]; simp [← h]; ring
  have grow : ∑ _ : Fin (k + 1), (𝓛.index l * ∑ j, γ j + val l F) ≤ ∑ i, val l' (F' (c i)) := by
    simp only [val, ← mul_add, ← Finset.sum_add_distrib]
    rw [← mean fun _ => rfl]; gcongr with _ _ j
    refine le_of_le_of_eq ?_ ((B.gap_add (up j) _ D).trans (Finset.sum_congr rfl fun i _ => (keep i).excess (secs j i) (ring.subset l') D))
    exact add_le_add le_rfl ((B.G.triangle _ (⨅ i, _) _).trans (by rw [inj, add_zero]))
  refine ⟨(ENNReal.exists_le_of_sum_le Finset.univ_nonempty (grow.trans' (Finset.sum_le_sum fun _ _ => le_add_self))).elim fun i h => ⟨_, h.2⟩, fun {N Z m} free => ?_⟩
  have z := free.toIsSub
  have bound (j) : ∑ i, N.image Z ((Gen j l').mul (F' (c i) j)) (Rel j l') (Gen j l') D ≤ m * γ j + N.image Z ((Gen j l).mul (F j)) (Rel j l) ((Gen j l).mul (F j)) D := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) <| (N.sum_image_le (up j) (fun i => subset_map ((rel j).back le y (c i))) (fun _ => Gens.map_mono (sub j l')) Z D).trans <|
      add_le_add (free.self.gap ((up j 0).trans ((keep _).subset (secs j 0))) (fun i => (keep _).subset (secs j i)) (fun _ => (keep _).subset (ring.subset _)) D) ?_
    · rw [(free.respects _).image z (secs j i) ((rel j).subset _) (secs j i)]
      exact N.G.mono (N.ideal_mono Set.subset_union_right) (sup_le le_sup_left (N.ideal_union.trans_le (sup_le_sup (N.ideal_mono_left z.le) (z.ideal_mul_le (mult j i)))))
    · simp only [Space₂.image, N.ideal_union]
      grw [N.G.sup_le_add, N.G.eq_zero le_sup_left, zero_add]; exact N.G.anti_right (sup_le_sup_left le_sup_right _)
  suffices ∃ i ∈ Finset.univ, _ from this.elim fun i h => ⟨c i, h.2⟩
  refine ENNReal.exists_le_of_sum_le Finset.univ_nonempty ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← mean fun _ => rfl, ← Finset.mul_sum _ (fun i => val l' _)]
  grw [← grow, Finset.sum_le_sum fun j _ => bound j]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum _ γ, Finset.sum_const, nsmul_eq_mul]; exact le_of_eq (by ring)

end Levels
end FormsAsCovers.Blur.Image
