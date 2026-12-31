import AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.FamilyStatements
import AbelianVarieties.PadicPeriodBound.SiegelFamilies.Smoothness.SystemOfParameters

noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace L
section
open MvPolynomial
variable {F σ : Type} [Field F] [Fintype σ] {S : Set (MP σ F)}

theorem hsm {Q : MP σ F} {e} (h : Q.IsHomogeneous e) (κ : F) (x : σ → F) : eval (κ • x) Q = κ ^ e * eval x Q := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i, d i = e := by
    rw [← h (mem_support_iff.1 hd), ← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]; rfl
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

def ZeroLocusVanishingIdeal (S : Set (MP σ F)) : Ideal (MP σ F) where
  carrier := {f | Van S f}
  add_mem' ha hb x hx := by rw [map_add, ha x hx, hb x hx, add_zero]
  zero_mem' x _ := map_zero _
  smul_mem' c f h x hx := by rw [smul_eq_mul, map_mul, h x hx, mul_zero]

theorem zeroLocusVanishingIdeal_isPrime (h : Irr S) : (ZeroLocusVanishingIdeal S).IsPrime :=
  ⟨(Ideal.ne_top_iff_one _).2 fun k => h.1.elim fun x hx => by simpa using k x hx, fun k => h.2 _ _ k⟩

theorem zeroLocus_union_range_eq_empty_iff {m} {t : Fin m → MP σ F} : Zs (S ∪ Set.range t) = ∅ ↔ ∀ x ∈ Zs S, ¬∀ i, eval x (t i) = 0 := by
  rw [Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h x hx k => h x ⟨hx.1, ?_⟩, fun h x hx => h x ⟨hx.1, fun f k => hx.2 f (.inl k)⟩ fun i => hx.2 _ (.inr ⟨i, rfl⟩)⟩
  rintro f (u | ⟨i, rfl⟩)
  exacts [hx.2 f u, k i]

theorem drop [Infinite F] (hS : Frm S Set.univ) {m} {t : Fin (m + 1) → MP σ F} (h1 : ∀ i, (t i).IsHomogeneous 1)
    (h2 : ∀ x ∈ Zs S, ¬∀ i, eval x (t i) = 0) {Q : MP (Fin (m + 1)) F} (h0 : Q ≠ 0) (hQ : Van S (aeval t Q)) : Dm S m := by
  obtain ⟨v, hv⟩ : ∃ v, eval v (X 0 * Q) ≠ 0 := by
    by_contra! k
    exact mul_ne_zero (X_ne_zero 0) h0 (MvPolynomial.funext fun v => (k v).trans (map_zero _).symm)
  rw [map_mul, eval_X, mul_ne_zero_iff] at hv
  refine ⟨fun i => C (v 0) * t i.succ - C (v i.succ) * t 0, fun i => ((h1 _).C_mul _).sub ((h1 _).C_mul _), zeroLocus_union_range_eq_empty_iff.2 fun x hx k => ?_⟩
  have k' : ∀ i, v 0 * eval x (t i) = v i * eval x (t 0) := Fin.cases rfl fun i => by simpa [sub_eq_zero] using k i
  have k0 : eval x (t 0) ≠ 0 := fun u => h2 x hx fun i => (mul_eq_zero.1 ((k' i).trans (by rw [u, mul_zero]))).resolve_left hv.1
  have := hQ ((v 0 / eval x (t 0)) • x) ⟨smul_ne_zero (div_ne_zero hv.1 k0) hx.1, fun f hf =>
    (hS f hf).1.elim fun e he => by rw [hsm he, hx.2 f hf, mul_zero]⟩
  rw [← aeval_eq_eval, comp_aeval_apply, aeval_eq_eval] at this
  refine hv.2 (Eq.trans ?_ this)
  congr 2
  funext i
  rw [aeval_eq_eval, hsm (h1 i), pow_one, div_mul_eq_mul_div, k', mul_div_cancel_right₀ _ k0]

theorem dimension_le_of_card_le (m : ℕ) (h : Fintype.card σ ≤ m) : Dm S m := by
  obtain ⟨e⟩ : Nonempty (σ ↪ Fin m) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  refine ⟨Function.extend e X 0, fun i => ?_, zeroLocus_union_range_eq_empty_iff.2 fun x hx k => hx.1 (funext fun i => ?_)⟩
  · by_cases u : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := u
      rw [e.injective.extend_apply]; exact isHomogeneous_X _ _
    · rw [Function.extend_apply' _ _ _ u]; exact isHomogeneous_zero _ _ _
  · simpa [e.injective.extend_apply] using k (e i)
end

end L
open L

open MvPolynomial in
theorem parRow_of : ParRow := by
  intro F σ _ _ _ S r hS hI hd
  haveI := zeroLocusVanishingIdeal_isPrime hI
  have key : ∀ k, Dm S (r + 1 + k) → Dm S (r + 1) := by
    intro k
    induction k with
    | zero => exact id
    | succ k ih =>
      rintro ⟨t, h1, h2⟩
      obtain ⟨e⟩ : Nonempty (Option (Fin (r + 1)) ↪ Fin (r + 1 + k + 1)) := Function.Embedding.nonempty_of_card_le (by simp)
      obtain ⟨Q, h0, hQ⟩ := E.dep_any (I := ZeroLocusVanishingIdeal S) hd (t ∘ e)
      rw [← aeval_rename] at hQ
      exact ih (drop hS h1 (zeroLocus_union_range_eq_empty_iff.1 h2) ((map_ne_zero_iff _ (rename_injective _ e.injective)).2 h0) hQ)
  have := key _ (dimension_le_of_card_le _ (Nat.le_add_left _ _))
  refine ⟨this, fun e h he hh => ?_⟩
  obtain ⟨t, h1, h2⟩ := this
  obtain ⟨d, h0, g, hg⟩ := E.alg_dvd (I := ZeroLocusVanishingIdeal S) hd t hh
  have sub : Zs (insert h S) ⊆ Zs S := fun x hx => ⟨hx.1, fun f k => hx.2 f (.inr k)⟩
  refine drop ?_ h1 (fun x hx => zeroLocus_union_range_eq_empty_iff.1 h2 x (sub hx)) h0 fun x hx => ?_
  · rintro f (rfl | k)
    exacts [⟨⟨e, he⟩, fun _ => trivial⟩, hS f k]
  · have := hg x (sub hx)
    rwa [map_add, map_mul, hx.2 h (.inl rfl), mul_zero, zero_add] at this

end MumfordTateTateForms.LG.LevelRing
