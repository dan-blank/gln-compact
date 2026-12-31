import GaussianModel.FormsAsCovers.RankModules.Galois.Main
import GaussianModel.FormsAsCovers.RankModules.Galois.Mean
import GaussianModel.FormsAsCovers.RankModules.RationalFiltrations.BoundedDepth

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Finset Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding Action)

variable {k Ω : Lin} [Tensor k] [Complete k] [Products k] [Tensor Ω] [Complete Ω] [Products Ω]
  {G : Type} [Group G] [TopologicalSpace G] (ρ : Action G Ω) (j : SitedFieldEmbedding k Ω) {ι : Type} {S : Set Site} {Δ : Set G} {Y : Ω.Sub Unit}

def Kron.extend (M : Kron k ι) (j : SitedFieldEmbedding k Ω) : Kron Ω ι where
  toMod := .of M.countable (up j '' M.ring)
  spare := M.spare
  spare_countable := M.spare_countable
  disjoint := M.disjoint
  letter i := up j (M.letter i)
  letter_mem i := Subring.subset_closure (.inl ⟨_, M.letter_mem i, rfl⟩)
  letter_lies i := (up j).lies_iff.2 (M.letter_lies i)
  p := up j M.p
  q := up j M.q
  p_mem := ⟨Subring.subset_closure (.inl ⟨_, M.p_mem.1, rfl⟩), (up j).lies_iff.2 M.p_mem.2⟩
  q_mem := ⟨Subring.subset_closure (.inl ⟨_, M.q_mem.1, rfl⟩), (up j).lies_iff.2 M.q_mem.2⟩
  p_idem := by rw [← map_mul, M.p_idem]
  q_idem := by rw [← map_mul, M.q_idem]
  l := M.l
  l_mem := M.l_mem

theorem exists_mean_of_definable {A : Set (Op Ω)} {B : Set (Op k)} {s : ℕ → Finset G} {e : ℕ → G → Op Ω} (w : ∀ n, IsWeights S (s n) (e n))
    (l : ∀ a ∈ A, Lies S a) (lim : ∀ a ∈ A, ∃ b ∈ B, Tendsto (fun n => ∑ g ∈ s n, e n g * up (ρ g) a) atTop (𝓝 (up j b))) (d : Definable A Y) :
    ∃ X, Definable B X ∧ Tendsto (fun n => mean (s n) (e n) (ρ · Y)) atTop (𝓝 (j X)) := by
  have o {Y} (d : Definable A Y) g : On S (ρ g Y) := by simpa using definable_on d l
  have l' {a} (m : a ∈ A) g := (up (ρ g)).lies_iff.2 (l a m)
  induction d with
  | bot => exact ⟨⊥, .bot, by simp [mean]⟩
  | top => exact ⟨⊤, .top, by simp [(w _).mean_top]⟩
  | img m _ h =>
    obtain ⟨X, x, t⟩ := h; obtain ⟨b, n, u⟩ := lim _ m
    exact ⟨_, x.img n, by simpa only [(w _).img_mean (l' m), img_up] using (tendsto_img u t).1⟩
  | pre m d h =>
    obtain ⟨X, x, t⟩ := h; obtain ⟨b, n, u⟩ := lim _ m
    refine ⟨_, x.pre n, ?_⟩
    have := (tendsto_img u t).2
    simp only [(w _).pre_mean (l' m) (o d), ← pre_map] at this ⊢
    exact this
  | sup _ _ h h' =>
    obtain ⟨X, x, t⟩ := h; obtain ⟨X', x', t'⟩ := h'
    exact ⟨_, x.sup x', by simpa [mean_sup] using t.sup_nhds t'⟩
  | inf d d' h h' =>
    obtain ⟨X, x, t⟩ := h; obtain ⟨X', x', t'⟩ := h'
    exact ⟨_, x.inf x', by simpa [(w _).mean_inf (o d) (o d')] using t.inf_nhds t'⟩
  | @lim Z Y d c h =>
    choose X x t using h
    have iso {Y Z} (y : Definable A Y) (z : Definable A Z) n : dist (mean (s n) (e n) (ρ · Y)) (mean (s n) (e n) (ρ · Z)) = dist Y Z :=
      (w n).dist_mean (o y) (o z) (by simp) (by simp) fun g => by simpa using (ρ g).rk_eq (Y ⊔ Z)
    have same a b : dist (X a) (X b) = dist (Z a) (Z b) := by simpa [iso (d a) (d b), eq_comm] using (t a).dist (t b)
    obtain ⟨V, v⟩ := cauchySeq_tendsto_of_complete (u := X) (by simpa only [Metric.cauchySeq_iff, same] using c.cauchySeq)
    refine ⟨V, .lim x v, Metric.tendsto_nhds.2 fun ε p => ?_⟩
    have p : 0 < ε / 3 := by positivity
    obtain ⟨i, a, b⟩ := ((Metric.tendsto_nhds.1 c _ p).and (Metric.tendsto_nhds.1 ((j.continuous.tendsto _).comp v) _ p)).exists
    refine (Metric.tendsto_nhds.1 (t i) _ p).mono fun n h => (dist_triangle4 _ (mean (s n) (e n) (ρ · (Z i))) (j (X i)) _).trans_lt ?_
    rw [iso (.lim d c) (d i), dist_comm]; simp only [Function.comp] at b; linarith

variable [IsTopologicalGroup G] [CompactSpace G]

theorem Kron.exists_means (M : Kron k ι) (Y : Ω.Sub Unit) {A : Set (Op Ω)} (cA : A.Countable) (sub : A ⊆ (M.extend j).ring) (fixed : ρ.fixed = j.range)
    (dense : Dense Δ) (cS : S.Countable) : ∃ (T : Set Site) (X : k.Sub Unit) (s : ℕ → Finset G) (e : ℕ → G → Op Ω), S ∪ M.sites ∪ M.spare ⊆ T ∧ On T Y ∧
      (∀ n, ↑(s n) ⊆ Δ ∧ IsWeights T (s n) (e n)) ∧ Tendsto (fun n => mean (s n) (e n) (ρ · Y)) atTop (𝓝 (j X)) ∧
      (∀ a, Lies T a → rk (img a X) = rk (img (up j a) Y) ∧ (Keeps (up j a) Y → Keeps a X)) ∧ (∀ a ∈ A, Lies T a) ∧
      ∀ a ∈ A, ∃ b ∈ M.ring, Tendsto (fun n => ∑ g ∈ s n, e n g * up (ρ g) a) atTop (𝓝 (up j b)) := by
  have fin {a} (m : a ∈ (M.extend j).ring) : ∃ F ⊆ M.naturalOrOffSiteOperators j, F.Countable ∧ a ∈ Subring.closure F := by
    have two {a b c : Op Ω} (f : ∀ R : Subring (Op Ω), a ∈ R → b ∈ R → c ∈ R) : (∃ F ⊆ M.naturalOrOffSiteOperators j, F.Countable ∧ a ∈ Subring.closure F) →
        (∃ F ⊆ M.naturalOrOffSiteOperators j, F.Countable ∧ b ∈ Subring.closure F) → ∃ F ⊆ M.naturalOrOffSiteOperators j, F.Countable ∧ c ∈ Subring.closure F :=
      fun ⟨_, l, c, x⟩ ⟨_, l', c', y⟩ => ⟨_, Set.union_subset l l', c.union c',
        f _ (Subring.closure_mono Set.subset_union_left x) (Subring.closure_mono Set.subset_union_right y)⟩
    exact Subring.closure_induction (fun a m => ⟨{a}, Set.singleton_subset_iff.2 m, by simp, Subring.subset_closure rfl⟩) ⟨∅, by simp⟩ ⟨∅, by simp⟩
      (fun _ _ _ _ => two fun _ => add_mem) (fun _ _ => by simp) (fun _ _ _ _ => two fun _ => mul_mem) m
  obtain ⟨F, tools, cF, gen⟩ : ∃ F ⊆ M.naturalOrOffSiteOperators j, F.Countable ∧ A ⊆ Subring.closure F := by
    choose! F l c m using fun a (m : a ∈ A) => fin (sub m)
    exact ⟨_, Set.iUnion₂_subset l, cA.biUnion c, fun a x => Subring.closure_mono (Set.subset_biUnion_of_mem x) (m a x)⟩
  obtain ⟨π, -, rfl⟩ := exists_idem Y
  have := (cF.insert π).to_subtype
  obtain ⟨T, cT, big, l'⟩ : ∃ T : Set Site, T.Countable ∧ S ∪ M.sites ∪ M.spare ⊆ T ∧ ∀ a : ↥(insert π F), Lies T a.1 := by
    obtain ⟨T, c, l⟩ := exists_lies fun a : ↥(insert π F) => a.1
    exact ⟨_, ((cS.union M.countable).union M.spare_countable).union c, Set.subset_union_left, fun a => (l.apply a).mono Set.subset_union_right⟩
  obtain ⟨B, φ, s, e, mem', rat, w, lim⟩ := exists_direct_image ρ j fixed dense cT l'
  have l (a : F) : Lies T a.1 := l' ⟨a, .inr a.2⟩
  have mem (a : F) : a.1 ∈ B := mem' ⟨a, .inr a.2⟩
  have lπ : ∀ a ∈ ({π} : Set _), Lies T a := fun a m => l' ⟨a, .inl m⟩
  have d : Definable {π} π.range := img_top (a := π) ▸ .img rfl .top
  have lF {a} (m : a ∈ Subring.closure F) : Lies T a := (Subring.closure_le (t := lying _ T)).2 (fun a m => l ⟨a, m⟩) m
  have ring : Subring.closure F ≤ (M.ring.comap φ).map B.subtype := Subring.closure_le.2 fun a m => ⟨⟨a, mem ⟨a, m⟩⟩, show φ _ ∈ M.ring by
    obtain ⟨b, n, rfl⟩ | o := tools m
    · exact (rat b ((up j).lies_iff.1 (l ⟨_, m⟩))).elim fun _ e => e.symm ▸ n
    · exact M.mem_of_lies <| (up j).lies_iff.1 <| (isClosed_lying _).mem_of_tendsto (lim _) <| .of_forall fun n => sum_mem fun g _ =>
        mul_mem (((w n).2.lies g).mono (by grind)) ((up (ρ g)).lies_iff.2 o), rfl⟩
  obtain ⟨X, x, t⟩ := exists_mean_of_definable ρ j (B := .univ) (w · |>.2) lπ (fun a m => ⟨_, trivial, lim ⟨a, mem' ⟨a, .inl m⟩⟩⟩) d
  have ranks {Z V} (o : On T Z) (t : Tendsto (fun n => mean (s n) (e n) (ρ · Z)) atTop (𝓝 (j V))) : rk V = rk Z := by
    simpa [Function.comp_def, fun n => (w n).2.rk_mean (X := (ρ · Z)) (r := rk Z) (by simp [o]) (by simp), eq_comm] using (continuous_rk.tendsto _).comp t
  have main a (o : Lies T a) : rk (img a X) = rk (img (up j a) π.range) ∧ (Keeps (up j a) π.range → Keeps a X) := by
    obtain ⟨m, q⟩ := rat a o
    have o := (up j).lies_iff.2 o
    have u := (tendsto_img (lim ⟨_, m⟩) t).1
    simp only [(w _).2.img_mean fun g => (up (ρ g)).lies_iff.2 o, img_up, q] at u
    exact ⟨ranks (by have := Op.lies_iff.1 o; have := definable_on d lπ; unfold img; in_class) u, fun k => j.le_iff.1 <|
      le_of_tendsto_of_tendsto' u t fun n => sup_mono_fun fun g _ => img_mono ((ρ g).le_iff.2 k)⟩
  exact ⟨T, X, s, e, big, definable_on d lπ, w, t, main, fun _ m => lF (gen m), fun a m => let ⟨b, n, q⟩ := ring (gen m); ⟨_, n, q ▸ lim b⟩⟩

end FormsAsCovers.Labels
