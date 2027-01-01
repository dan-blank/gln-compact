import GaussianModel.MaassForms.Variety.Volume.HighPowers

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology Volume
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  [Nonempty ι] {X : ∀ n, Sys (Ω n)} {ξ η : 𝓕.Cl} {t v C Λ Λ' : ℝ}

theorem hasVolume (x : 𝓕.Rational X) : 𝓕.HasVolume X (𝓕.volume (𝓕.cls X)) := by
  classical exact lists_univ.volume_eq (.cls (𝓕 := 𝓕) X) ▸ lists_univ.hasVolume x

theorem hull_slow (x : 𝓕.Rational X) :
    ∀ᶠ k in 𝓕.slow, ∀ Λ, 0 ≤ Λ → (𝓕.scale k).hull (fun n => X n ^ k n) Λ = min (𝓕.volume (𝓕.cls X)) Λ := by
  classical
  have up (N : ℕ) : ∀ᶠ k in 𝓕.slow, ∀ ε > 0, (𝓕.scale k).hull (fun n => X n ^ k n) N ≤ 𝓕.volume (𝓕.cls X) + ε := by
    refine slow_forall_pos (fun ε e => ?_) fun _ _ _ _ _ _ => by linarith
    obtain ⟨η, p, h⟩ := (eventually_mem_nhdsWithin.and (hasVolume x N N.cast_nonneg _ (half_pos e))).exists
    exact hull_slow_le x.over p N.cast_nonneg (h.mono fun m h => by linarith [le_of_abs_le h, min_le_left (𝓕.volume (𝓕.cls X)) N])
  filter_upwards [eventually_countable_forall.2 up, lists_univ.le_hull x] with k up low Λ l
  have o : (𝓕.scale k).Over _ := x.over.pows k
  exact (le_min ((hull_mono o l (Nat.le_ceil Λ)).trans (le_of_forall_pos_le_add (up _))) (price_hull_le_parameter₂ o l)).antisymm
    (lists_univ.volume_eq (.cls (𝓕 := 𝓕) X) ▸ low Λ l)

theorem volume_up (h : Nef ξ) : ∀ᶠ k in 𝓕.slow, (𝓕.scale k).volume (𝓕.up k ξ) = 𝓕.volume ξ := by
  obtain ⟨X, x, rfl⟩ := h.exists_cls
  filter_upwards [up_cls x, x.slow, slow_pos, slow_mul (hull_slow x)] with k e y p a
  obtain ⟨k', a, b, p'⟩ := (a.and ((hull_slow y.rational).and slow_pos)).exists
  simp only [𝓕.scale_scale p p', ← pow_mul] at b
  obtain ⟨Λ, l, u, v⟩ := ((eventually_ge_atTop 0).and ((eventually_ge_atTop (𝓕.volume (𝓕.cls X))).and
    (eventually_ge_atTop ((𝓕.scale k).volume (𝓕.up k (𝓕.cls X)))))).exists
  simpa only [← e, min_eq_left u, min_eq_left v] using (b Λ l).symm.trans (a Λ l)

theorem volume_nonneg (h : Nef ξ) : 0 ≤ 𝓕.volume ξ := by
  classical exact lists_univ.volume_eq h ▸ pow_nonneg (edge_nonneg ..) _

theorem volume_mono (h : Nef ξ) (h' : Nef η) (l : ξ ≤ η) : 𝓕.volume ξ ≤ 𝓕.volume η := by
  classical
  have u := lists_univ (ι := ι)
  rw [u.volume_eq h, u.volume_eq h']
  exact pow_le_pow_left₀ (edge_nonneg ..) (edge_mono u.nodup h h' l) _

theorem volume_smul (h : Nef ξ) (p : 0 ≤ t) : 𝓕.volume (t • ξ) = t ^ Fintype.card ι * 𝓕.volume ξ := by
  classical rw [lists_univ.volume_eq h, lists_univ.volume_eq (h.smul p), lists_univ.edge_smul h p, mul_pow]

theorem bogomolov {α : Type} {s : Finset α} {c Λ : α → ℝ} (x : 𝓕.Rational X) (p : ∀ j ∈ s, 0 ≤ c j ∧ 0 ≤ Λ j)
    (h : ∀ r, 0 ≤ r → ∑ j ∈ s, c j * min (r ^ Fintype.card ι) (Λ j) ≤ r) :
    (∑ j ∈ s, c j * 𝓕.hull X (Λ j)) ^ Fintype.card ι ≤ 𝓕.volume (𝓕.cls X) := by
  classical
  rw [lists_univ.volume_eq (.cls X)]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun j m => mul_nonneg (p j m).1 (hull_nonneg x.over (p j m).2)) (lists_univ.sum_le ⟨p, h⟩ x) _

theorem hull_pow_le (x : 𝓕.Rational X) (l : 0 ≤ Λ) : 𝓕.hull X Λ ^ Fintype.card ι ≤ 𝓕.volume (𝓕.cls X) * Λ ^ (Fintype.card ι - 1) := by
  obtain rfl | l := l.eq_or_lt
  · rw [(price_hull_le_parameter₂ x.over l).antisymm (hull_nonneg x.over l), zero_pow Fintype.card_ne_zero]
    exact mul_nonneg (volume_nonneg (.cls X)) (by positivity)
  obtain ⟨k, card⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos (α := ι))
  obtain ⟨r, r0, rfl⟩ := exists_root k l
  have := bogomolov x (under_single k r0).1 (card ▸ (under_single k r0).2)
  rw [Finset.sum_singleton, mul_pow, inv_pow, inv_mul_le_iff₀' (by positivity), pow_right_comm] at this
  simpa [card] using this

end
end Maass.Varieties
