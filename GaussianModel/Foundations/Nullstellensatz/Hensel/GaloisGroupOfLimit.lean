import GaussianModel.Foundations.Nullstellensatz.Hensel.CocycleSolutions
import GaussianModel.Foundations.Nullstellensatz.Flat.GenericMaps

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Hensel
open Galois Set Filter Topology Equiv

set_option linter.unusedSectionVars false

variable {I ι : Type} [Finite ι] {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, Complete (K i)]
  (C : ∀ i, Closure (K i)) {L Ω : Lin} [Tensor L] [Complete L] [Tensor Ω] [Complete Ω] (Λ : SitedUltraproduct 𝒰 K L) [Λ.Termwise]
  (Λ' : SitedUltraproduct 𝒰 (fun i => (C i).Ω) Ω) [Λ'.Termwise] {G : Type} [Group G] [MetricSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] {S : Set Site} {g : Perm Site}

theorem exists_true_cocycles (B : TheoremB) (lie : NoSmallSubgroups G) (rich : ∀ i, Rich (K i)) {c : Label L G} (x : c.IsCocycle S g) :
    ∃ (v : ∀ i, Label (K i) G) (S' g' : _), Rough.Maps 1 S g S' g' ∧ (∀ i, (v i).IsCocycle S' g') ∧ Λ.Tends (v ·) c := by
  obtain ⟨r, t, o, k⟩ := Λ.exists_rough_cocycle x
  obtain ⟨S₁, g₁, n, d, maps, room⟩ := Rough.exists_universal x.countable x.disjoint
  have (i : I) : Nonempty {v : Label (K i) G // v.IsCocycle S₁ g₁} := by
    obtain ⟨u, e⟩ := Label.exists_of_finite (fun _ : Unit => (⊤ : (K i).Sub Unit)) (by simp) (by simp)
    exact ⟨_, ((Label.solves_iff (u := u.map fun _ => 1) d).2 ⟨.map (Label.in_of_finite fun t => e t ▸ Class.top _), rfl⟩).isCocycle n d⟩
  obtain ⟨v, near⟩ := exists_diagonal_pos (l := 𝒰.1) (A := fun i => {v : Label (K i) G // v.IsCocycle S₁ g₁}) (p := fun ε i v => Within ε (r i) v.1)
    (fun ε p => let ⟨δ, q, h⟩ := B G lie ε p; (k δ q).mono fun i y => by
      obtain ⟨v, S', g', m, z, w⟩ := (h _ (rich i) _ _ _ y).2
      obtain ⟨π, fix, m⟩ := room S' g' z.countable z.disjoint m
      replace w := (within_emb (perm π)).2 w
      simp only [On.fixed (Rough.mem _ y.on _) fix] at w
      exact ⟨⟨_, z.maps m n d⟩, w⟩) fun _ l k => k.mono (Rough.unions _) (unions_label _) l
  refine ⟨(v ·), S₁, g₁, maps, fun i => (v i).2, .of_approx (fun V => ⟨_, n.union (n.image g₁), fun i => (v i).2.on V⟩) (fun _ => unions_label _)
    fun ε p => ⟨_, _, t, by simpa using within_round c measurable_id' (by simp [p.le]), (near ε p).mono fun _ => .symm⟩⟩

abbrev act (γ : ∀ i, (C i).Γ) : SitedFieldEmbedding Ω Ω := Λ'.fEmb Λ' fun i => (C i).ρ (γ i)

abbrev base : SitedFieldEmbedding L Ω := Λ.fEmb Λ' fun i => (C i).j

theorem act_mul (γ γ') (X : Ω.Sub ι) : act C Λ' (γ * γ') X = act C Λ' γ' (act C Λ' γ X) := by
  obtain ⟨X, s, rfl⟩ := Λ'.surjective X
  simp only [Λ'.fEmb_lim Λ' _ s, Λ'.fEmb_lim Λ' _ (supported_fEmb _ s), Pi.mul_apply, Action.mul_apply]

theorem act_base (γ) (X : L.Sub ι) : act C Λ' γ (base C Λ Λ' X) = base C Λ Λ' X := by
  obtain ⟨X, s, rfl⟩ := Λ.surjective X
  simp only [Λ.fEmb_lim Λ' _ s, Λ'.fEmb_lim Λ' _ (supported_fEmb _ s), fun i => (C i).ρ.fixed_apply.1 ((C i).fixed ▸ (C i).j.range_self (X i))]

theorem mem_base {X : Ω.Sub ι} (h : ∀ γ, act C Λ' γ X = X) : ∃ Y, base C Λ Λ' Y = X := by
  obtain ⟨X, s, rfl⟩ := Λ'.surjective X
  have ⟨S, c, o⟩ := s
  obtain ⟨S', c', -, room⟩ := Rough.exists_room c c
  choose γ Y l using fun i => exists_near (X i)
  choose T n t using fun i => exists_on (Y i)
  choose π fix sub using fun i => room _ (n i)
  have y := supported_of_on (c.union c') fun i => On.mono (On.image (t i) (π i)) (sub i)
  have z := ((Λ'.lim_eq_iff s (supported_fEmb _ s)).1 ((h γ).symm.trans (Λ'.fEmb_lim Λ' _ s))).const_mul 2
  rw [mul_zero] at z
  refine ⟨_, (Λ.fEmb_lim Λ' _ y).trans ((Λ'.lim_eq_iff s (supported_fEmb _ y)).2 (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) z)).symm⟩
  simpa [On.fixed (o i) (fix i)] using ((perm (π i)).dist_eq _ _).trans_le (l i)

def ActsLim (u : Label Ω G) (ψ : ∀ i, (C i).Γ →ₜ* G) : Prop :=
  ∀ γ, ∃ x, Tendsto (fun i => ψ i (γ i)) 𝒰 (𝓝 x) ∧ u.image (act C Λ' γ).toEmb = u.map (· * x⁻¹)

variable {C Λ'}

theorem ActsLim.of_tends {w : ∀ i, Label (C i).Ω G} {u} {ψ : ∀ i, (C i).Γ →ₜ* G} (t : Λ'.Tends (w ·) u) (h : ∀ i, Acts (C i).ρ (w i) (ψ i)) :
    ActsLim C Λ' u ψ := fun γ => by
  obtain ⟨x, -, l⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map fun i => ψ i (γ i)) (by simp)
  have k : Λ'.Tends (fun i => (w i).image ((C i).ρ (γ i)).toEmb) (u.image (act C Λ' γ).toEmb) := t.fEmb _
  refine ⟨x, l, k.unique (.of_approx k.supported k.unions fun ε p => ⟨_, _, t.map (f := (· * x⁻¹)) (by fun_prop),
    within_map u _ _ (by simp [p.not_gt, p.le]), ?_⟩)⟩
  have c := Continuous.tendstoUniformly (fun x y : G => y * x⁻¹) (continuous_snd.mul continuous_fst.inv) x
  refine (Tendsto.eventually (f := fun i => ψ i (γ i)) l (Metric.tendstoUniformly_iff.1 c ε p)).mono fun i k => ?_
  rw [h]; exact .symm (within_map _ _ _ (by simp [(k _).not_gt, p.le]))

theorem ActsLim.translate {u : Label Ω G} {ψ} (h : ActsLim C Λ' u ψ) (y : G) : ActsLim C Λ' (u.map (· * y)) fun i => conj (ψ i) y := fun γ =>
  let ⟨x, t, e⟩ := h γ; ⟨_, (t.const_mul y⁻¹).mul_const y, by rw [Label.image_map, e]; simp [mul_assoc]⟩

variable (C Λ')

theorem exists_actsLim (B : TheoremB) (lie : NoSmallSubgroups G) (rich : ∀ i, Rich (K i)) {c : Label L G} (x : c.IsCocycle S g) {N : Lin} [Tensor N]
    [Complete N] (σ : SitedFieldEmbedding Ω N) {u' : Label N G} (s : u'.Solves (c.image (σ.comp (base C Λ Λ')).toEmb) S g) :
    ∃ u ψ, u' = u.image σ.toEmb ∧ ActsLim C Λ' u ψ := by
  obtain ⟨v, S', g', maps, y, t⟩ := exists_true_cocycles Λ B lie rich x
  have z := t.isCocycle y
  choose w ψ sol acts using fun i => exists_solution (C i) (rich i) (y i)
  obtain ⟨u, tu⟩ := Λ'.exists_tends w z.countable fun i => (sol i).1
  have k := SitedUltraproduct.Tends.solves (v := fun i => (v i).image (C i).j.toEmb) (t.fEmb fun i => (C i).j) tu (fun i => (y i).image _) sol
  obtain ⟨a, e⟩ := (k.image σ).exists_eq_map (solves_extend s maps) z.disjoint
  exact ⟨_, _, by rw [e, Label.image_map], (ActsLim.of_tends tu acts).translate a⟩

theorem exists_embedding (B : TheoremB) (rich : ∀ i, Rich (K i)) (D : Closure L) : ∃ τ : SitedFieldEmbedding D.Ω Ω, τ.comp D.j = base C Λ Λ' := by
  have r := Λ.rich rich
  obtain ⟨N, _, _, σ, h⟩ := amalgamate (I := Unit) (fun _ => D.j) (fun _ => D.largest.1) (fun _ => r) fun _ => base C Λ Λ'
  obtain ⟨τ, h⟩ := h ()
  suffices k : ∀ ⦃ι : Type⦄ [Finite ι] (X : D.Ω.Sub ι), σ.range (τ X) from
    (σ.exists_lift τ k).imp fun _ e => SitedFieldEmbedding.ext fun _ _ X => σ.eq_iff.1 ((e _).trans (h X))
  obtain ⟨H, -, e⟩ := (theorem_A D.ρ D.faithful (topHasPackingsAndExchange_fixed D r)).surjOn (a := σ.range.preimage τ)
    (D.fixed.trans_le (D.j.range_le.2 fun _ _ X => by simp [h]))
  refine fun ι _ X => e.le (D.ρ.fixedBy_apply.2 fun γ m => ?_)
  suffices γ = 1 by simp [this]
  by_contra n
  obtain ⟨G, _, _, _, _, _, φ, lie, k, onto, ker⟩ := exists_lie D.Γ (compl_singleton_mem_nhds (Ne.symm n))
  have := onto.compactSpace k
  borelize G
  obtain ⟨u, acts⟩ := exists_acts D r ⟨φ, k⟩
  obtain ⟨S, s, o⟩ := u.exists_on
  obtain ⟨g, d⟩ := Site.exists_disjoint s s
  obtain ⟨c, x, sol⟩ := acts.exists_cocycle o s d
  obtain ⟨v, -, q, -⟩ := exists_actsLim C Λ Λ' B lie rich x σ (u' := u.image τ.toEmb) (by
    convert sol.image τ using 1; exact Label.ext fun _ _ => (h _).symm)
  refine ker γ (Label.translate_injective (u := u) ((acts γ).symm.trans ?_)) rfl
  simpa using Label.ext (u := u.image (D.ρ γ).toEmb) (v := u) fun V _ =>
    D.ρ.fixedBy_apply.1 (e.ge (X := u V) (σ.range_apply.2 ⟨v V, congrArg (· V) q.symm⟩)) γ m

theorem theorem89Closed_of (B : TheoremB) : UltraproductSeparablyClosed := by
  intro I 𝒰 _ K _ _ rich L _ _ Λ _ closed E galois ι _ X
  have C i := (nonempty_closure (rich i)).some
  obtain ⟨D⟩ := nonempty_closure (Λ.rich rich)
  obtain ⟨Ω, _, _, Λ', _⟩ := exists_fUltra 𝒰 fun i => (C i).Ω
  obtain ⟨τ, lift⟩ := exists_embedding C Λ Λ' B rich D
  obtain ⟨σ, e⟩ := D.largest.2 E.Ω E.j galois
  obtain ⟨Y, h⟩ := mem_base C Λ Λ' (X := τ (σ X)) fun γ => by
    obtain ⟨Y, s, e⟩ := Λ'.surjective (τ (σ X))
    simp only [← e, Λ'.fEmb_lim Λ' _ s, fun i =>
      (C i).ρ.fixed_apply.1 ((C i).fixed ▸ (C i).j.range_apply.2 (closed i (C i).toExtension (C i).largest.1 (Y i)))]
  rw [← lift, ← e] at h
  exact ⟨Y, by simpa using h⟩

end GaussianFoundations.Nullstellensatz.Hensel
