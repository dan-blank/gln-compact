import ArtinConjecture.SolubleLayers.Lagrangians.UnitBall
import ForMathlib.Compatibility.MemLp
import ArtinConjecture.SolubleLayers.Lagrangians.ChangeOfRing
import ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
namespace ArtinSoluble.T
open Filter Ultra IsLocalRing Polynomial Topology
variable {F : Type} [NormedField F] [IsUltrametricDist F]

namespace Ball
lemma lim_congr {a b : ℕ → Ball F} (h : ∀ᶠ n in hyperfilter ℕ, a n = b n) : lim a = lim b :=
  Subtype.ext (((hasLim a).congr (h.mono fun _ => congrArg _)).unique (hasLim b))
lemma isAdicComplete [CompleteSpace F] {J : Ideal (Ball F)} (hf : J.FG) (h : J ≤ maximalIdeal _) : IsAdicComplete J (Ball F) := by
  obtain ⟨t, rfl⟩ : ∃ t, J = Ideal.span {t} := (IsBezout.isPrincipal_of_FG J hf).1
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (mem_max.1 (h (Ideal.mem_span_singleton_self t)))
  have e (x : Ball F) (n : ℕ) : x ∈ Ideal.span {t} ^ n ↔ ‖x.1‖ ≤ ‖t.1‖ ^ n := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_iff]; simp
  apply Iwasawa.Adic.isAdicComplete_of <;> simp only [e]
  · exact fun x hx => Subtype.ext (norm_le_zero_iff.1 (ge_of_tendsto' ht hx))
  · intro f hf
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := fun n => (f n).1) _
      (fun m n h => by rw [dist_eq_norm]; exact hf m n h) ht)
    exact ⟨⟨z, mem_ball.2 (le_of_tendsto' hz.norm fun _ => norm_le _)⟩,
      fun n => le_of_tendsto (hz.const_sub (f n).1).norm (eventually_atTop.2 ⟨n, hf n⟩)⟩

variable [IsAlgClosed F]
end Ball

lemma exists_reindex {s : ℕ → Prop} (h : ∀ᶠ n in hyperfilter ℕ, s n) : ∃ e : ℕ → ℕ, (∀ n, s (e n)) ∧ ∀ᶠ n in hyperfilter ℕ, e n = n := by
  classical
  obtain ⟨m, hm⟩ := h.exists
  exact ⟨fun n => if s n then n else m, fun n => by dsimp only; split_ifs <;> assumption, h.mono fun _ h => if_pos h⟩

theorem HasThreeRoots.lim {ι : Type} [LinearOrder ι] {n r d : ℕ} {e : ι → ℤˣ} {D D' Db : ℕ → Finset ι → Ball F}
    (h : ∀ᶠ i in hyperfilter ℕ, HasThreeRoots n r d e (D i) (D' i) (Db i)) :
    HasThreeRoots n r d e (fun J => Ball.lim (D · J)) (fun J => Ball.lim (D' · J)) fun J => Ball.lim (Db · J) := by
  obtain ⟨s, h, hs⟩ := exists_reindex h
  convert (HasThreeRoots.pi h).map Ball.lim using 2 <;> exact Ball.lim_congr (hs.mono fun _ h => by simp only [h])
end ArtinSoluble.T
