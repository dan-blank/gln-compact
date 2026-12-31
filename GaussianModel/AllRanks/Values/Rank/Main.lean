import GaussianModel.AllRanks.Values.Rank.AlmostEveryPlace
import GaussianModel.AllRanks.ShtukaLowerBound.Main

noncomputable section

namespace Grand

open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory 𝔸

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n]

inductive Sight.UsesOnly (m : Mirror (matrices L) n) : Sight n (Sht (matrices L) n) → Prop
  | second (H : FarHeight (matrices L) n) : UsesOnly m H.sight
  | first (H : FarHeight (matrices L) n) : UsesOnly m (H.sight.mirror m)
  | protected flow {s} : UsesOnly m s → ∀ ξ, UsesOnly m (s.flow ξ)
  | protected act {s} : UsesOnly m s → ∀ g : linearGL n, UsesOnly m (s.act g)

variable [NeZero n]

private theorem disc_even {s : Sight n (Sht (matrices L) n)} (f : s.IsFar) (φ : Exponent n) : disc (s.ρ φ) (s.ρ φ.exponentFieldMirror.exponentFieldMirror) = 0 := by
  obtain ⟨ψ, rfl⟩ : ∃ ψ, ψ + ψ = φ := ⟨(2⁻¹ : ℝ) • φ, by module⟩
  have e : (ψ + ψ).exponentFieldMirror.exponentFieldMirror.val = Chain.shrink (-1 : ℚˣ) ψ.val + ψ.val := by
    ext x; simp only [Exponent.val_exponentFieldMirror, Test.fmirror_fmirror]; simp [Chain.shrink_apply]; ring
  rw [e, Exponent.val_add, s.ρ.add, s.ρ.add, disc_comm]
  refine le_antisymm ((disc_mul ..).trans ?_) (disc_nonneg ..)
  simpa only [Value.disc_shrink f, zero_add, map_one, one_smul] using (f.disc_mult 1 ψ).le

theorem Sight.UsesOnly.exists_far {m : Mirror (matrices L) n} {s : Sight n _} (h : s.UsesOnly m) : ∃ (j : SitedFieldEmbedding _ s.world) (ρ : Scalars n s.world),
    Sight.IsFar (W := matrices L) ⟨s.world, j, ρ⟩ ∧ (∀ {ι : Type} [Finite ι] (X : Lin.Sub _ ι), j X = s.emb (m.symm X)) ∧
      ∀ σ : Exponent n, disc (ρ σ) (s.ρ σ.exponentFieldMirror) = 0 := by
  induction h with
  | second H =>
    refine ⟨_, _, .first H m.symm, fun _ => rfl, fun σ => ?_⟩
    simpa only [map_one, one_smul, Scalars.comp_apply, Operator.fmirror_apply, Exponent.val_exponentFieldMirror] using (Sight.IsFar.second H).disc_mult 1 σ.exponentFieldMirror
  | first H =>
    refine ⟨H.emb, H.scalars, .second H, by simp, fun σ => ?_⟩
    simpa only [Scalars.comp_apply, Operator.fmirror_apply, Exponent.val_exponentFieldMirror] using disc_even (.second H) σ
  | flow _ ξ h =>
    obtain ⟨j, ρ, far, e, d⟩ := h
    exact ⟨_, _, far.flow ξ, by simp [e, Mirror.map_flow], fun σ => by simpa using d (ξ.exp • σ)⟩
  | act _ g h =>
    obtain ⟨j, ρ, far, e, d⟩ := h
    refine ⟨_, _, (far.flow (absDet g.1).log).act ⟨_, inverseTransposeOverField_mem g.2⟩, by simp [e, m.symm.act_apply _ g.2], fun σ => ?_⟩
    simpa [Test.fmirror_act, smul_smul, Real.exp_log (absDet_pos g.1), (absDet_pos g.1).ne'] using d (absDet g.1 • inverseTransposeOverField g.1 • σ)

namespace Value

omit [NeZero n] [HasField n] in
theorem val_eq_of_basis (B : Exponent.Basis n) {c c' : Chain n} (h : ∀ i, c.val (B.fn i) = c'.val (B.fn i)) : c.val = c'.val :=
  AddMonoidHom.ext fun φ => (hasSum_val B c φ).unique (by simpa only [h] using hasSum_val B c' φ)

theorem ae_planar {β J : Type} [Finite β] [Countable J] {𝒰 : Ultrafilter J} [Unbounded (𝒰 : Filter J)] {s : β → FarHeightComposite L n} {H m}
    (uses : ∀ b, (s b).UsesOnly m) (e : H = fun b => (s b).height) (S : ModeratePlaces H 𝒰) {u : Exponent n → J → InvertibleMatrixClass (Sht (matrices L) n)}
    (a : ∀ b σ, (s b).Agrees 𝒰 (u σ) σ) {t : Set (Exponent n)} (count : t.Countable) :
    ∀ᵐ x ∂S.μ, ∃ c : Chain n, c.IsFixed ∧ c.IsPlanar ∧ ∀ σ ∈ t, c.val σ = S.order (u σ) x := by
  subst e
  obtain ⟨B⟩ := Exponent.HasBasis.out n
  choose j ρ far emb scalars using fun b => (uses b).exists_far
  let s' (b) : FarHeightComposite L n := ⟨_, far b⟩
  let T : Place.Transfer (fun b => (s' b).height) fun b => (s b).height :=
    ⟨m.symm.emb.toPartialFieldEmb ⊤, le_top, S.packings, S.swaps, by rintro _ _ _ ⟨C, -, rfl⟩; exact ⟨C, trivial, (m.symm.map_const C).symm⟩,
      @fun _ _ X b _ _ _ z => show HasSize ((s b).emb (m.symm X)) _ _ from emb b X ▸ z⟩
  let v (σ : Exponent n) (i) := InvertibleMatrixClass.emb m.emb (u σ.exponentFieldMirror i)
  have back (σ i) : InvertibleMatrixClass.emb m.symm.emb (v σ i) = u σ.exponentFieldMirror i := by rw [← InvertibleMatrixClass.emb_comp, Lower.emb_congr (σ' := .id _) (by simp), InvertibleMatrixClass.emb_id]
  have agrees (b σ) : (s' b).Agrees 𝒰 (v σ) σ := squeeze_zero (fun _ => disc_nonneg ..) (fun i => by
    change disc (InvertibleMatrixClass.emb (j b) _) (ρ b σ) ≤ _
    rw [show j b = (s b).emb.comp m.symm.emb from SitedFieldEmbedding.ext fun _ _ => emb b, InvertibleMatrixClass.emb_comp, back]
    exact (disc_triangle _ ((s b).ρ σ.exponentFieldMirror) _).trans (add_le_of_nonpos_right ((disc_comm ..).trans (scalars b σ)).le)) (a b σ.exponentFieldMirror)
  have units : AreUnits (fun b => (s' b).height) ρ 𝒰 v := ⟨fun _ _ => InvertibleMatrixClass.over_top, fun b σ => (agrees b σ).congr fun _ => ((s' b).disc_map ..).symm⟩
  filter_upwards [ae_chain rfl S a (count.union ((Set.countable_range B.fn).union (Set.countable_range fun i => (B.fn i).exponentFieldMirror))),
    ae_halfPlanar rfl S a (Set.countable_range B.fn), ae_halfPlanar rfl (S.comap T) agrees (Set.countable_range B.fn),
    ae_all_iff.2 fun i => S.order_comap T (units.scalarlike (B.fn i))] with x ⟨c, fixed, e⟩ ⟨c₁, h₁, e₁⟩ ⟨c₂, h₂, e₂⟩ o
  refine ⟨c, fixed, (h₁.of_val (val_eq_of_basis B fun i => ?_)).isPlanar (h₂.of_val (val_eq_of_basis B fun i => ?_)), fun σ i => e σ (.inl i)⟩
  · rw [e _ (.inr (.inl ⟨i, rfl⟩)), e₁ _ ⟨i, rfl⟩]
  rw [Chain.fieldMirror_val, e _ (.inr (.inr ⟨i, rfl⟩)), e₂ _ ⟨i, rfl⟩, o]
  simp only [T, InvertibleMatrixClass.map_toPartialFieldEmb, back]

theorem hasPlanar (𝓖 : Setting L n) {m} (uses : ∀ s ∈ 𝓖.sights, s.UsesOnly m) (S : ModeratePlaces (Place.listed (FarHeightComposite.heights 𝓖.sights)) (hyperfilter ℕ))
    (t : Set (Exponent n)) (count : t.Countable) : ∀ᵐ x ∂S.μ, ∃ c : Chain n, c.IsFixed ∧ c.IsPlanar ∧ ∀ σ ∈ t, c.val σ = S.order (𝓖.u σ) x := by
  choose s m e using fun j => (FarHeightComposite.forall_heights (P := fun h => ∃ s ∈ 𝓖.sights, h = s.height)).2 (fun s m => ⟨s, m, rfl⟩) _
    ((FarHeightComposite.heights 𝓖.sights).equivFin.symm j).2
  exact ae_planar (fun b => uses _ (m b)) (funext e) S (fun b σ => ((𝓖.tracks σ).gap (m b)).mono_left Nat.hyperfilter_le_atTop) count

end Value

theorem Setting.exists_usesOnly (two : 2 ≤ frank n) (m) {S : Finset (FarHeightComposite L n)} (uses : ∀ s ∈ S, s.UsesOnly m) {T : Set (FarHeightComposite L n)} (c : T.Countable) :
    ∃ 𝓖 : Setting L n, (∀ s ∈ 𝓖.sights, s.UsesOnly m) ∧ S ⊆ 𝓖.sights ∧ ∀ s ∈ T, ∀ ψ, s.Agrees atTop (𝓖.u ψ) ψ := by
  classical
  obtain ⟨S', shape, low⟩ := Lower.exists_low two m
  obtain ⟨𝓖, e, h⟩ := low (S'.subset_union_left (s₂ := S)) c
  refine ⟨𝓖, e ▸ Finset.forall_mem_union.2 ⟨fun s i => ?_, uses⟩, e ▸ Finset.subset_union_right, h⟩
  obtain ⟨H, rfl | rfl⟩ := shape s i
  exacts [.second H, .first H]

end Grand
