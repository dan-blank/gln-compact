import GaussianModel.MaassForms.TwoLegs.Patterns.GaussianModelDigits
import GaussianModel.Foundations.Sites.PermutationStableClasses

noncomputable section
namespace Maass.Legs.Patterns
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.Motives.Readings.Values Filter Topology Finset
open scoped Classical
variable {L L' : Lin} [World L] [World L'] {ε : ℝ}

variable (L) in
structure Model (Ω G H : Type) (j : ℕ) (c ε δ : ℝ) where
  Y : (Ω → G) → L.Sub Unit
  neutral (q) : Neutral (Y q)
  rk_eq (q) : rk (Y q) = 1 / 2
  indep {q : Ω → Fin j → G} {K : Lin} [Ranked K] (e : Emb L K) (X) : Uniform q → ∑ i, rk (X ⊓ e (Y (q · i))) ≤ j * (rk X / 2 + ε)
  factor {Q : Ω → H} : Uniform Q → ∃ Z, Neutral Z ∧ ∀ ψ : H → G, Uniform ψ → rk Z / 2 + c ≤ rk (Z ⊓ Y fun x => ψ (Q x))
  rare {q q' : Ω → G} : Uniform q → Uniform q' → pr (fun x => q x ≠ q' x) ≤ δ → dist (Y q) (Y q') ≤ ε

variable (L) in
def HasModels : Prop := ∃ c > 0, ∀ ε ∈ Set.Ioc 0 c, ∃ j > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ (Ω G H : Type) [Power 2 Ω],
  Nat.card G = 2 ^ n → Nat.card H = 2 ^ (4 * n) → Nonempty (Model L Ω G H j c ε δ)

theorem HasModels.map (h : HasModels L) (φ : Emb L L') (n : ∀ X : L.Sub Unit, Neutral X → Neutral (φ X)) : HasModels L' := by
  refine h.imp fun c h => ⟨h.1, fun ε p => ?_⟩
  obtain ⟨j, p, δ, q, h⟩ := h.2 ε p
  refine ⟨j, p, δ, q, h.mono fun _ h Ω G H _ a b => ?_⟩
  exact (h Ω G H a b).map fun M => ⟨fun q => φ (M.Y q), fun _ => n _ (M.neutral _), by simp [M.rk_eq], fun e => M.indep (e.comp φ),
    fun u => let ⟨Z, z, h⟩ := M.factor u; ⟨φ Z, n Z z, by simpa only [← φ.map_inf, φ.rk_eq]⟩, by simpa only [φ.dist_eq] using @M.rare⟩

theorem rk_inf_le {K : Lin} [Ranked K] (X Y Z : K.Sub Unit) : rk (X ⊓ Y) ≤ rk (X ⊓ Z) + dist Y Z := by
  linarith [(abs_le.1 ((abs_rk_sub_le _ _).trans (dist_inf_inf X Y X Z))).2, dist_self X]

theorem uniform_eval {α G : Type} [Finite α] [Finite G] [Nonempty G] (i : α) : Uniform fun x : α → G => x i :=
  (Uniform.equiv (.funUnique Unit G)).comp (.restrict (Function.injective_of_subsingleton fun _ => i))

variable (L) in
theorem eventually_sum_le (p : 0 < ε) (l : ε ≤ 1 / 2) : ∀ᶠ j : ℕ in atTop, ∀ B : ℕ → L.Sub Unit, Pairwise (fun a b => GaussianFoundations.Indep (B a) (B b)) →
    (∀ a, rk (B a) ≤ 1 / 2 + ε) → ∀ (τ : Aut L) {K : Lin} [Ranked K] (e : Emb L K) X,
      ∑ i ∈ range j, rk (X ⊓ e (τ • B i)) ≤ j * (rk X / 2 + 3 * ε) := by
  filter_upwards [eventually_sum_min_binTail p] with j h B i r τ K _ e X
  have s := sum_sorted_le (X := B) (j := j) (fun _ => True) (fun Y => -rk (X ⊓ e (τ • Y))) (by simp) (by simp) (fun {a b} _ _ => by
    have := rk_sup_add_inf (X ⊓ e (τ • a)) (X ⊓ e (τ • b))
    rw [← inf_inf_distrib_left] at this
    simp; linarith [rk_mono (le_inf_sup (a := X) (b := e (τ • a)) (c := e (τ • b)))]) (by simp)
  simp only [sum_neg_distrib, neg_le_neg_iff] at s
  refine s.trans ((sum_le_sum fun k _ => le_min (rk_mono inf_le_left) ((rk_mono inf_le_right).trans ?_)).trans
    ((h (1 / 2 + ε) _ 1 (by positivity) (by linarith) (rk_nonneg X) zero_le_one).trans ?_))
  · simpa [sorted_eq_atLeast (i.set_pairwise _)] using rk_atLeast_le (s := range j) (i.set_pairwise _) (by linarith) (fun a _ => r a) (k + 1)
  · have : rk X ≤ 1 := by simpa using rk_mono (le_top (a := X))
    gcongr _ * ?_; nlinarith

variable {I A : Type} [Fintype A] [Nontrivial A] [MeasurableSpace A] [MeasurableSingletonClass A] [Infinite I] (V : Gaussian L I A)

theorem Gaussian.exists_indep {G : Type} {j n : ℕ} (c : Nat.card G = Fintype.card A ^ n) {q : (I → A) → Fin j → G} (s : Samples q) :
    ∃ (τ : Aut L) (T : ℕ → Finset I), (∀ i, #(T i) = n) ∧ Pairwise (fun a b => Disjoint (T a) (T b)) ∧ ∀ i, V.flag (q · i) = τ • V.value (T i) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by simp [c])
  obtain ⟨e⟩ := (Finite.card_eq (α := Fin n → A) (β := G)).1 (by simp [c])
  obtain ⟨f⟩ : Nonempty (ℕ × Fin n ↪ I) := ⟨(Encodable.encode' _).trans (Infinite.natEmbedding I)⟩
  let g : Fin j × Fin n ↪ I := (Fin.valEmbedding.prodMap (.refl _)).trans f
  obtain ⟨γ, h⟩ := s.exists_gate_comp_eq_of_samples (π' := fun x (i : Fin j) => e fun b => x (f (i, b)))
    (.of_reads (.of_digits (T := univ.map g) fun x y => by simp [funext_iff, Set.EqOn, g]; grind) (by simp [Nat.card_fun, c, ← pow_mul, mul_comm]))
  refine ⟨V.gate γ, fun i => univ.map ((Function.Embedding.sectR i _).trans f), by simp, fun a b n => by simp [disjoint_left, n.symm], fun i => ?_⟩
  rw [← V.gate_smul_flag_comp γ, V.flag_eq (γ := 1) (T := univ.map ((Function.Embedding.sectR i.1 _).trans f)) (by simp [h, funext_iff, Set.EqOn])]; simp

end Maass.Legs.Patterns
