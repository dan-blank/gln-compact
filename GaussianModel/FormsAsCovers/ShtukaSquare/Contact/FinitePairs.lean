import GaussianModel.FormsAsCovers.ShtukaSquare.Contact.Limit
import GaussianModel.AllRanks.MirrorAutomorphism.LangFrameLimit

noncomputable section

namespace FormsAsCovers.Blur.Contact

open Grand GaussianFoundations.Galois Maass Filter Topology Far Finset MeasureTheory
open GaussianFoundations hiding red
open GaussianFoundations.Laurent (lin)
open GaussianFoundations.Integers (constants)
open QuaternionForms (VField Lim)

section

variable {k Ω : Lin} [Sited k] [Tensor Ω] {B Λ I ι : Type} [Finite ι] (e : Formula k B Λ ι)

theorem gap_eq_counts (j : SitedFieldEmbedding k Ω) (T) (X : Ω.Sub ι) : e.gap j T X - e.domain.value j T - e.kernel.value j T =
    rk X + rk (e.rel.comap .inr) - 2 * rk ((j e.rel ⊓ X.comap .snd).comap .inr) - 2 * solCount e.frame ((j e.rel ⊓ X.comap .snd).map .fst) (e.kernels T) := by
  let f : Formula Ω B Λ ι := ⟨e.toLayout, j e.rel ⊓ X.comap .snd⟩
  obtain ⟨g, a, b, c⟩ := ((e.eventually_gap j T X).and ((e.eventually_rank j T).and (f.eventually_rank (.id Ω) T))).exists
  have val : f.eval (.id Ω) T g = X ⊓ e.eval j T g := by ext; simp [f, Formula.eval, Lin.Sub.Rel]; tauto
  have ker : f.kernel.value (.id Ω) T = e.kernel.value j T := congrArg (solCount e.frame · (e.kernels T)) (by ext; simp [f])
  rw [val, Formula.rank, ker] at c
  rw [← a, dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm _ X, b, c, Formula.rank]
  simp only [RankTest.value, f, SitedFieldEmbedding.id_apply]; ring

variable (𝒰 : Ultrafilter I) {K : I → Lin} [∀ i, Tensor (K i)] (j : ∀ i, SitedFieldEmbedding k (K i)) (T : ∀ i, B → Λ → (K i).Sub Unit) [∀ b l, HasLim (T · b l)]

theorem tendsto_value (t : RankTest k B Λ) : Tendsto (fun i => t.value (j i) (T i)) 𝒰 (𝓝 (t.value (.ulim 𝒰 j) fun b l => ulim 𝒰 (T · b l))) :=
  tendsto_solutionCount_ulim 𝒰 t.frame (j · t.coeff) fun i => t.kernels (T i)

theorem tendsto_gap (X : ∀ i, (K i).Sub ι) [HasLim X] :
    Tendsto (fun i => e.gap (j i) (T i) (X i)) 𝒰 (𝓝 (e.gap (.ulim 𝒰 j) (fun b l => ulim 𝒰 (T · b l)) (ulim 𝒰 X))) := by
  have h {Ω : Lin} [Tensor Ω] := gap_eq_counts (Ω := Ω) e
  simp only [sub_eq_iff_eq_add] at h
  simp only [h]
  refine (((((tendsto_rk_ultralimit 𝒰 X).add_const _).sub (.const_mul _ ?_)).sub (.const_mul _ ?_)).add (tendsto_value ..)).add (tendsto_value ..)
  · simpa using tendsto_rk_ultralimit 𝒰 fun i => (j i e.rel ⊓ (X i).comap .snd).comap .inr
  · simpa using tendsto_solutionCount_ulim 𝒰 e.frame (fun i => (j i e.rel ⊓ (X i).comap .snd).map .fst) fun i => e.kernels (T i)

end

variable {L : Lin} [World L] [Arith L] {n : ℕ} {ι : Type} [Finite ι] {ε : ℝ}

theorem eventually_card_lt (ψ : ContinuousProfile n) (p : bulk ψ < ε) : ∀ᶠ g in recedingFilter n, #(vectors g ψ) / density g < ε := by
  have l := (ENNReal.lt_ofReal_iff_toReal_lt ψ.hasCompactSupport.isCompact.measure_ne_top).2 p
  simp only [ψ.hasCompactSupport.isCompact.measure_eq_biInf_integral_hasCompactSupport, iInf_lt_iff, ENNReal.ofReal_lt_ofReal_iff'] at l
  obtain ⟨f, c, s, one, pos, l, -⟩ := l
  let χ : ContinuousProfile n := ⟨⟨f, c⟩, s⟩
  refine ((tendsto_finsum χ).eventually_lt_const l).mono fun g h => (div_le_div_of_nonneg_right ?_ (density_pos g).le).trans_lt h
  have one t (m : t ∈ vectors g ψ) : χ (address g t) = 1 := one (subset_tsupport _ (mem_vectors.1 m))
  rw [finsum_eq_sum_of_support_subset (s := vectors g χ) _ fun _ => mem_vectors.2, cast_card, ← sum_congr rfl one]
  exact sum_le_sum_of_subset_of_nonneg (fun t m => by simp [one t m]) fun _ _ _ => pos _

variable [HasField n]

def Low (p : Nat.Primes) (g : GL (Fin n) 𝔸) (l : Cond n) : Prop := ∀ t ∈ vectors g l.1, Mirror.IsLow p t

structure IsDisc {p} (𝕜 : Residue (matrices L) p) {E : Type} [VField E] (j : SitedFieldEmbedding 𝕜.k (lin E)) (x : FarPoint n) (s : ℝ) (T : FarModel (lin E) n) : Prop where
  moves (θ w l) : Low p x.g l → dist (red θ (T w l)) (red θ (j (𝕜.pointModel x s w l))) ≤ 2 * θ * (#(vectors x.g l.1) / density x.g / w)
  special (t : RankTest 𝕜.k Pos (Cond n)) {ε : ℝ} : (∀ a, Low p x.g (t.label a)) → 0 < ε →
    ∃ᶠ β in directions x.g, t.value (.id _) (𝕜.pointModel ⟨x.g, β⟩ s) ≤ t.value j T + ε

variable (m : Mirror (matrices L) n) {E : m.I → Type} [∀ i, VField (E i)] {F : Type} [VField F] (Λ : Lim m.𝒰 E F) {j : ∀ i, SitedFieldEmbedding (m.𝕜 i).k (lin (E i))}
  {x : m.I → FarPoint n} {T : ∀ i, FarModel (lin (E i)) n}

instance instHasLimIUnitPointModel𝕜Scale (w l) : HasLim fun i => (m.𝕜 i).pointModel (x i) (m.scale i) w l :=
  .of_on (levels (matrices L)).finite.countable fun i => ((m.𝕜 i).point.toPPoint ⊤).on trivial (on_ultralimit (.of_forall fun _ => (levels _).on_model))

variable (j x T) in
structure Discs : Prop where
  lifts (i) : (m.𝕜 i).Lifts (m.c i).g (m.c i).α (x i)
  disc (i) : IsDisc (m.𝕜 i) (j i) (x i) (m.scale i) (T i)
  hasLim (w l) : HasLim (T · w l)

variable {m}

namespace Discs

variable (d : Discs m j x T)
include d

theorem tendsto_recedingFilter : Tendsto (fun i => (x i).g) m.𝒰 (recedingFilter n) :=
  fun _ s => (m.tendsto_g.eventually (Mirror.eventually_of_agree s)).mono fun i h => h _ _ (d.lifts i).agree

theorem low (l : Cond n) : ∀ᶠ i in m.𝒰, Low (m.p i) (x i).g l := (m.tendsto_cofinite.eventually (Mirror.eventually_isLow_of_compact l.1.hasCompactSupport)).mono
  fun i h t k => h _ t (d.lifts i).agree.2 (subset_tsupport _ (mem_vectors.1 k))

theorem most {P : FarPoint n → Prop} (h : ∀ᶠ y in generic (matrices L) n, P y) : ∀ᶠ i in m.𝒰, ∀ᶠ β in directions (x i).g, P ⟨(x i).g, β⟩ :=
  (tendsto_stableRecedingFilter.2 ⟨d.tendsto_recedingFilter, .of_forall fun i => (d.lifts i).linear.stable⟩).eventually (eventually_most _ h)

variable {J : SitedFieldEmbedding m.field (lin F)} (exact : Exact J) (val : ∀ {ι : Type} [Finite ι] (X : m.field.Sub ι), J X = limPoint Λ (SitedFieldEmbedding.uprod m.𝒰 j X))
include exact val

end Discs

end FormsAsCovers.Blur.Contact
