import GaussianModel.Foundations.Galois.CompactGaloisGroups.TensorPowers
import GaussianModel.Foundations.Ultralimits.Sites

noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology MeasureTheory
open scoped symmDiff Pointwise
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace Example

theorem exists_field {T J : Type} [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ] {f : J → T → T}
    (h : ∀ j, MeasurePreserving (f j) μ μ) :
    ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (σ : J → SitedFieldEmbedding Ω Ω) (k : SubField Ω) (u : Set T → Ω.Sub Unit),
      k.HasPackings ∧ k.Swaps ⊤ ∧ (∀ j, k ≤ .equalizer (σ j) (.id Ω)) ∧ (∀ j V, MeasurableSet V → σ j (u V) = u (f j ⁻¹' V)) ∧
        ∀ V V', MeasurableSet V → MeasurableSet V' → dist (u V) (u V') = μ.real (V ∆ V') := by
  classical
  let I := Finset {V : Set T // MeasurableSet V} × Finset J × ℕ
  obtain ⟨𝒰, l⟩ := Ultrafilter.exists_le (atTop ×ˢ atTop ×ˢ atTop : Filter I)
  have big : Tendsto (fun i : I => i.2.2) 𝒰 atTop := (tendsto_snd.comp tendsto_snd).mono_left l
  have sets V : ∀ᶠ i : I in 𝒰, V ∈ i.1 := by simpa using (tendsto_fst.mono_left l).eventually_ge_atTop {V}
  have maps j : ∀ᶠ i : I in 𝒰, j ∈ i.2.1 := by simpa using ((tendsto_fst.comp tendsto_snd).mono_left l).eventually_ge_atTop {j}
  have small := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp big
  have := Unbounded.of_tendsto big
  choose n t near π matched using fun i : I => exists_sample μ i.1 i.2.1 h (Nat.one_div_pos_of_nat (n := i.2.2))
  have (m : ℕ) : NeZero m.factorial := ⟨m.factorial_ne_zero⟩
  let P := Families.supported fun i : I => lin (Fin (n i + 1) × Fin i.2.2.factorial)
  obtain ⟨Ω, _, Λ, _⟩ := UltraOn.exists_tensor 𝒰 P
  let τ j (i : I) := relabel ((π i j).prodCongr (.refl (Fin i.2.2.factorial)))
  have p j {ι : Type} [Finite ι] {X} (x : P (ι := ι) X) : P fun i => τ j i (X i) := x.imp fun _ m => ⟨m.1, fun i => (τ j i).on (m.2 i)⟩
  have (j : J) : ∃ σ : SitedFieldEmbedding Ω Ω, ∀ {ι : Type} [Finite ι] {X}, P (ι := ι) X → σ (Λ.lim X) = Λ.lim fun i => τ j i (X i) := by
    obtain ⟨σ, e⟩ := Λ.exists_emb Λ (fun i => (τ j i).toEmb) (p j)
    refine ⟨⟨σ, fun g X => ?_⟩, e⟩
    obtain ⟨X, x, rfl⟩ := Λ.surjective X
    rw [← Λ.lim_perm g x, e x, e (P.perm_mem g x), ← Λ.lim_perm g (p j x)]; simp only [SitedFieldEmbedding.map_perm]
  choose σ e using this
  obtain ⟨s⟩ : Nonempty Site := inferInstance
  have ev (V : Set T) : P fun i => event s (Prod.fst ⁻¹' (t i ⁻¹' V)) := ⟨{s}, by simp, fun _ => on_event ..⟩
  have packing {ι : Type} [Finite ι] {Φ} (x : P (ι := ι ⊕ Unit) Φ) (h : ∀ᶠ i in 𝒰, IsPacking (Φ i) ∧ ∀ j, τ j i (Φ i) = Φ i) :
      IsPacking (Λ.lim Φ) ∧ (⨅ j, SubField.equalizer (σ j) (.id Ω)) (Λ.lim Φ) := by
    have k {κ : Type} [Finite κ] (f : Mat _ κ) (h : ∀ᶠ i in 𝒰, Φ i ⊓ ker f = ⊥) : Λ.lim Φ ⊓ ker f = ⊥ := by
      have := Λ.lim_congr (P.inf x (P.comap P.bot)) P.bot h
      rwa [Λ.lim_inf x (P.comap P.bot), Λ.lim_comap _ P.bot, Λ.lim_bot, Λ.lim_bot] at this
    refine ⟨⟨⟨Λ.lim fun i => packBase (Φ i), ?_⟩, ?_, k _ (h.mono fun _ h => h.1.functional), k _ (h.mono fun _ h => h.1.injective)⟩,
      SubField.iInf_apply.2 fun j => (e j x).trans (Λ.lim_congr (p j x) x (h.mono fun _ h => h.2 j))⟩
    · have b : P fun i => packBase (Φ i) := P.comap (P.map x)
      rw [← Λ.lim_map _ x, ← Λ.lim_pow b]; exact Λ.lim_congr (P.map x) (P.pow b) (h.mono fun _ h => h.1.packs.map_fst)
    · rw [← Λ.lim_map _ x, ← Λ.lim_top]; exact Λ.lim_congr (P.map x) P.top (h.mono fun _ h => h.1.target)
  refine ⟨Ω, ‹_›, Λ.complete Families.closed_supported, σ, ⨅ j, .equalizer (σ j) (.id Ω),
    fun V => Λ.lim fun i => event s (Prod.fst ⁻¹' (t i ⁻¹' V)), fun ι _ _ => ?_, fun g R _ fix ι _ X _ ε pos => ?_, iInf_le _,
    fun j V m => ?_, fun V V' m m' => ?_⟩
  · have (i : I) : ∃ Φ, On {s} (ι := ι ⊕ Unit) Φ ∧ (Nat.card ι ≤ i.2.2 → IsPacking Φ ∧ ∀ j, τ j i Φ = Φ) := by
      by_cases c : Nat.card ι ≤ i.2.2
      · obtain ⟨m, d⟩ := Nat.dvd_factorial Nat.card_pos c
        obtain ⟨r⟩ : Nonempty (Fin i.2.2.factorial ≃ ι × Fin m) := Finite.card_eq.1 (by simpa)
        exact (exists_packing r s).imp fun _ h => ⟨h.1, fun _ => ⟨h.2.1, fun _ => h.2.2 _⟩⟩
      · exact ⟨⊥, Class.bot _, c.elim⟩
    choose Φ o q using this
    exact ⟨_, packing ⟨{s}, by simp, o⟩ ((big.eventually_ge_atTop _).mono q)⟩
  · obtain ⟨X, x, rfl⟩ := Λ.surjective X
    have ⟨A, c, o⟩ := x
    choose Θ a o b d using fun i => exists_swap g _ (o i)
    have y : P Θ := ⟨_, c.union (c.image g), fun i => On.mono (o i) (Set.sep_subset ..)⟩
    obtain ⟨q, m⟩ := packing y (.of_forall fun i => ⟨a i, fun _ => d i _⟩)
    refine ⟨_, m, Λ.on_lim y (.of_forall fun i => On.mono (o i) fun s m r => m.2 (fix s r)), q, ?_⟩
    suffices turn (Λ.lim Θ) (Λ.lim X) = Λ.lim fun i => turn (Θ i) (X i) by rwa [this, funext b, Λ.lim_perm g x, dist_self]
    have z : P fun i => packAlong ι (Θ i) := P.inter fun _ => P.comap y
    simp only [turn, pack]
    rw [Λ.lim_map _ (P.inf z (P.comap (P.left x))), Λ.lim_inf z (P.comap (P.left x)), Λ.lim_comap _ (P.left x), Λ.lim_left x]
    simp only [packAlong]; rw [Λ.lim_inter fun _ => P.comap y]; simp only [Λ.lim_comap _ y]
  · refine (e j (ev V)).trans ((Λ.lim_eq_iff (p j (ev V)) (ev _)).2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ small))
    filter_upwards [sets ⟨V, m⟩, maps j] with i a b
    rw [relabel_event, dist_event]
    refine (share_fst ((π i j ⁻¹' (t i ⁻¹' V)) ∆ (t i ⁻¹' (f j ⁻¹' V)))).trans_le ((share_mono fun x d q => ?_).trans (matched i j b))
    have := q _ a; simp [Set.mem_symmDiff, this] at d
  · refine tendsto_nhds_unique (Λ.tendsto_dist (ev V) (ev V'))
      (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ small))
    filter_upwards [sets ⟨_, m.symmDiff m'⟩] with i a
    rw [dist_event, ← Set.preimage_symmDiff, share_fst, Real.dist_eq]; exact (near i _ a :)

theorem exists_action {Ω : Lin} [Tensor Ω] [Complete Ω] (σ : G → SitedFieldEmbedding Ω Ω) : ∃ (F : SubField Ω) (ρ : Action G F.lin),
    (∀ {ι : Type} [Finite ι] g (X : F.lin.Sub ι), F.incl (ρ g X) = σ g (F.incl X)) ∧
      ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, σ 1 X = X → (∀ g h, σ h (σ g X) = σ (g * h) X) → Continuous (σ · X) → F X := by
  let C : SubField Ω := ⟨⟨fun X => Continuous (σ · X), by simp [continuous_const], fun h k => by simpa using h.inf k,
    fun h => by simp only [Hom.map_map]; fun_prop, fun h => by simp only [Hom.map_comap]; fun_prop⟩,
    fun ι _ => isClosed_of_closure_subset fun X h => continuous_of_uniform_approx_of_continuous fun U m => by
      obtain ⟨ε, e, l⟩ := Metric.mem_uniformity_dist.1 m
      obtain ⟨Y, c, d⟩ := Metric.mem_closure_iff.1 h ε e
      exact ⟨_, c, fun g => l (by simpa)⟩,
    fun g _ h => by simpa using! (perm g).continuous.comp h⟩
  obtain ⟨F, m⟩ : ∃ F : SubField Ω, ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι},
      F X ↔ σ 1 X = X ∧ (∀ g h, σ h (σ g X) = σ (g * h) X) ∧ Continuous (σ · X) :=
    ⟨.equalizer (σ 1) (.id Ω) ⊓ ((⨅ (g) (h), .equalizer ((σ h).comp (σ g)) (σ (g * h))) ⊓ C), by simp [C]⟩
  have q {ι : Type} [Finite ι] (X : F.lin.Sub ι) := m.1 (F.incl_mem X)
  choose ρ e using fun g => F.incl.exists_lift ((σ g).comp F.incl) fun ι _ X => by
    rw [F.range_incl, m]; simpa [(q X).2.1, mul_assoc] using! (q X).2.2.comp (continuous_const_mul g)
  exact ⟨F, ⟨ρ, fun X => F.incl.eq_iff.1 ((e 1 X).trans (q X).1), fun g h X => F.incl.eq_iff.1 (by simp only [e, SitedFieldEmbedding.comp_apply, (q X).2.1]),
    fun X => F.incl.isometry.comp_continuous_iff.1 ((q X).2.2.congr fun g => (e g X).symm)⟩, fun g => e g, fun a b c => m.2 ⟨a, b, c⟩⟩

end Example

end GaussianFoundations.Galois
