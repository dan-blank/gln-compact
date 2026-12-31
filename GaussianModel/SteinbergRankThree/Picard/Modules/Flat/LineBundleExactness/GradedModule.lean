import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.LineBundleExactness.Subproducts

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology Finset Flat

noncomputable section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  {𝓕 : Family v.variety} {𝓛 : LeafFamily v} {Q R : ℕ → Set Site} {h J : ℕ} {φ : ℕ → Profile G} {κ : ℕ → ℝ} {Y Y' L L' : ℕ → Sys Ω}
  {B : Fin J → LeafSequence 𝓕 𝓛} {X : Graded v.variety h} {c : Fin J} {s : Setting v.variety} {u : Finset (Fin J)}

variable (φ X B u) in
abbrev corner (e : Deg J) : Sheaf v.variety := (X.term e.1).mul (partialTwigProduct φ B u e.2)

variable (φ X B s) in
def pieces (n : ℕ) : Pieces Ω J := ⟨fun e => s.top n (corner φ B X univ e), fun e => s.bot n (corner φ B X univ e)⟩

variable (φ κ X B s) in
structure Serves : Prop where
  off : s.copy.Off X.sites
  apart (n j) : Disjoint ((B j).sites n) (s.copy.sites n)
  suits (u : Finset _) {e : Deg J} : e.1 ≤ h → s.Suits 𝓕 (κ * ∏ j ∈ u, ((B j).copy φ 0).rank) (corner φ B X u e)

theorem _root_.SteinbergRankThree.Hodge.Setting.Suits.eventually_excess_top_bot_le {X : Sheaf v.variety} {c} (r : s.Suits 𝓕 κ X)
    (l : 𝓕.dimOf (κ * s.copy.rank) (X.mul s.copy).source (X.mul s.copy).kernel < c) : ∀ᶠ n in 𝓕.𝒰, exc (s.top n X) (s.bot n X) ≤ c * s.unit κ n := by
  filter_upwards [r.relations.corank _ (sub_pos.2 l)] with n e
  grw [Setting.top, Setting.bot, excess_mono₃ (Sheaf.le _ n) le_sup_right, Setting.unit]
  simp only [Pi.mul_apply] at e ⊢; linarith

theorem Serves.apart_partialTwigProduct (r : Serves φ κ B X s) (u k n) : Disjoint ((partialTwigProduct φ B u k).sites n) (s.copy.sites n) := by simp [partialTwigProduct_sites, r.apart]

theorem exists_width (B : Fin J → LeafSequence 𝓕 𝓛) (t : IsThin S φ) : ∃ A ≥ 0, ∀ k : Fin J → ℕ, ∀ᶠ n in 𝓕.𝒰,
    v.variety.Width ((∏ j, ((B j).copy φ (k j)).sys) n) (A * (1 + ∑ j, (k j : ℝ)) * 𝓕.unit n) := by
  refine ⟨∑ j, (|(B j).start| + |(B j).step| + 1), by positivity, fun k => ?_⟩
  filter_upwards [eventually_all.2 fun j => ((B j).hasWidth (k j)).width (c := (|(B j).start| + |(B j).step| + 1) * (1 + ∑ j, (k j : ℝ))) t <| by
    have : 0 ≤ (|(B j).start| + 1) * ∑ j, (k j : ℝ) + |(B j).step| := by positivity
    have : k j * (B j).step ≤ (∑ j, (k j : ℝ)) * |(B j).step| := by
      grw [← single_le_sum (f := fun j => (k j : ℝ)) (by simp) (mem_univ j), ← le_abs_self]
    linarith [le_abs_self (B j).start]] with n w
  rw [Finset.prod_apply, sum_mul, sum_mul]
  generalize 1 + ∑ j, (k j : ℝ) = K at *
  induction (univ : Finset (Fin J)) using cons_induction with
  | empty => exact v.variety.width_one
  | cons j _ _ i => rw [prod_cons, sum_cons]; exact v.variety.width_mul (w j) i

namespace Fresh

variable (f : Fresh B X.sites)
include f

variable (t : IsThin S φ)
include t

variable (r : Serves φ κ B X s)
include r

theorem size (x : X.Tempered 𝓕 κ) (y : 𝓕.Mild s.copy.sys) {a} (l : a ≤ h) : ∃ C : ℝ, ∀ k, ∀ᶠ n in 𝓕.𝒰,
    exc ((pieces φ B X s n).top (a, k)) ((pieces φ B X s n).bot (a, k)) ≤ C * (1 + ∑ c, (k c : ℝ)) ^ 2 * s.unit (κ * ∏ j, ((B j).copy φ 0).rank) n := by
  obtain ⟨c, b⟩ := ((x a l).mul (X.sites_eq a ▸ r.off) y).le
  obtain ⟨A, z, w⟩ := exists_width B t
  refine ⟨|c| * (1 + A) ^ 2 + 1, fun k => ?_⟩
  have q := r.suits univ (e := (a, k)) l
  have o : (partialTwigProduct φ B univ k).Off ((X.term a).mul s.copy).sites :=
    Copy.Off.union (X.sites_eq a ▸ f.off_partialTwigProduct t univ k) fun n => (r.apart_partialTwigProduct _ _ n).symm
  have d := (Family.dimOf_mul (𝓕 := 𝓕) (κ := κ * s.copy.rank) (Y := 1) o (Copy.on_source _) (Copy.on_kernel _)).trans_le <|
    ciSup_le fun Λ => b _ _ (by rw [mul_one, partialTwigProduct, ← leafSequenceProduct, f.sys_leafProduct]; exact w k) _ Λ.cast_nonneg
  simp only [pow_unit, ← Copy.mul_source, ← Copy.mul_kernel, ← Sheaf.mul_toCopy] at d
  rw [Sheaf.mul_right_comm, mul_right_comm κ, f.rank_partialTwigProduct t] at d
  have one : 1 ≤ 1 + ∑ c, (k c : ℝ) := le_add_of_nonneg_right (by positivity)
  generalize 1 + ∑ c, (k c : ℝ) = K at d one ⊢
  have : c * (1 + A * K) ^ 2 + 1 ^ 2 ≤ |c| * (K + A * K) ^ 2 + K ^ 2 := by gcongr; exact le_abs_self c
  dsimp only [pieces]
  exact q.eventually_excess_top_bot_le (d.trans_lt (by linarith))

end Fresh

end

end SteinbergRankThree.Picard.Modules
