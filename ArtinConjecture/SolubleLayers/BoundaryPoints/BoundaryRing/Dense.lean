import ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.AutomaticContinuity

noncomputable section

namespace ArtinSoluble.D.BoundaryPointRing

open Filter Topology P.Disc IsLocalRing TensorProduct

variable {p : ℕ} [Fact p.Prime] {O R A C ι : Type} [CommRing O] [Algebra O (PadicAlgCl p)] [CommRing R] [Algebra O R]
  [CommRing A] [Algebra (PadicAlgCl p) A] [NormedField C] [NormedAlgebra (PadicAlgCl p) C]

variable [hO : IsInt p O] {X : Set (R →ₐ[O] PadicAlgCl p)}

variable [CA.IsCNL O] [IsDomain O] [CA.IsCNL R] [Nonempty (R →ₐ[O] O)]

def pair (l : A →ₗ[PadicAlgCl p] C) : A ⊗[PadicAlgCl p] C →ₗ[PadicAlgCl p] C := LinearMap.mul' _ C ∘ₗ l.rTensor C

@[simp] theorem pair_tmul (l : A →ₗ[PadicAlgCl p] C) (a c) : pair l (a ⊗ₜ c) = l a * c := rfl

def Null (e : ι → R) (c : ι → C) : Prop := ∀ n : ℕ, ∀ ε > 0, ∀ᶠ i in cofinite, e i ∈ maximalIdeal R ^ n ∨ ‖c i‖ ≤ ε

theorem Null.summable [CompleteSpace C] {e : ι → R} {c : ι → C} (h : Null e c) {M : ℝ} (hc : ∀ i, ‖c i‖ ≤ M) {y : R → C}
    (hy : Lin p O y) : Summable fun i => y (e i) * c i := by
  have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (Metric.nhds_basis_ball.tendsto_right_iff.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := hy.bdd
  obtain ⟨a, a0, ha⟩ := exists_pos_mul_lt hε M
  obtain ⟨b, b0, hb⟩ := exists_pos_mul_lt hε N
  obtain ⟨n, hn⟩ := hy.cont a a0
  exact (h n b b0).mono fun i h => mem_ball_zero_iff.2 (h.elim (fun h => (norm_mul_le_of_le (hn _ h) (hc i)).trans_lt (by linarith))
    fun h => (norm_mul_le_of_le (hN _) h).trans_lt hb)

def Rep (f : R →+* A) (φ : (R →ₐ[O] PadicAlgCl p) → C) (w : A ⊗[PadicAlgCl p] C) : Prop :=
  ∃ (ι : Type) (e : ι → R) (c : ι → C) (M : ℝ), Null e c ∧ (∀ i, ‖c i‖ ≤ M) ∧
    (∀ x, HasSum (fun i => ptC C x (e i) * c i) (φ x)) ∧ ∀ l, HasSum (fun i => (l : A →ₗ[PadicAlgCl p] C) (f (e i)) * c i) (pair l w)

variable {f : R →+* A} {φ ψ : (R →ₐ[O] PadicAlgCl p) → C} {v w : A ⊗[PadicAlgCl p] C}

theorem Rep.add (h : Rep f φ v) (k : Rep f ψ w) : Rep f (φ + ψ) (v + w) := by
  obtain ⟨ι, e, c, M, he, hc, h1, h2⟩ := h
  obtain ⟨κ, e', c', M', he', hc', k1, k2⟩ := k
  refine ⟨_, Sum.elim e e', Sum.elim c c', max M M', fun n ε h => Set.finite_preimage_inl_and_inr.1 ⟨he n ε h, he' n ε h⟩,
    by simp [hc, hc'], fun x => HasSum.sum (h1 x) (k1 x), fun l => ?_⟩
  rw [map_add]
  exact HasSum.sum (h2 l) (k2 l)

theorem Rep.sum {s : Finset ι} {φ : ι → (R →ₐ[O] PadicAlgCl p) → C} {w : ι → A ⊗[PadicAlgCl p] C} (h : ∀ i ∈ s, Rep f (φ i) (w i)) :
    Rep f (∑ i ∈ s, φ i) (∑ i ∈ s, w i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨Unit, 0, 0, 0, by simp [Null], by simp, by simp, by simp⟩
  | cons i s hi ih => rw [Finset.forall_mem_cons] at h; simpa only [Finset.sum_cons] using h.1.add (ih h.2)

variable (hf : ∀ l : A →ₗ[PadicAlgCl p] C, Lin p O fun a => l (f a))
include hf

theorem Rep.mul [CompleteSpace C] (h : Rep f φ v) (k : Rep f ψ w) : Rep f (φ * ψ) (v * w) := by
  obtain ⟨ι, e, c, M, he, hc, h1, h2⟩ := h
  obtain ⟨κ, e', c', M', he', hc', k1, k2⟩ := k
  have null : Null (fun i : ι × κ => e i.1 * e' i.2) fun i => c i.1 * c' i.2 := fun n ε hε => by
    obtain ⟨a, a0, ha⟩ := exists_pos_mul_lt hε M'
    obtain ⟨b, b0, hb⟩ := exists_pos_mul_lt hε M
    exact (Set.Finite.prod (he n a a0) (he' n b b0)).subset fun i hi =>
      ⟨fun h => hi (h.imp (Ideal.mul_mem_right _ _) fun h => (norm_mul_le_of_le h (hc' _)).trans (by linarith)),
        fun h => hi (h.imp (Ideal.mul_mem_left _ _) fun h => (norm_mul_le_of_le (hc _) h).trans hb.le)⟩
  have bdd (i : ι × κ) := norm_mul_le_of_le (hc i.1) (hc' i.2)
  have fub {y : R → C} (hy : Lin p O y) {u : ι → C} {z} (h : HasSum (fun i => u i * c i) z)
      (k : ∀ i, HasSum (fun j => y (e i * e' j) * c' j) (u i)) : HasSum (fun i : ι × κ => y (e i.1 * e' i.2) * (c i.1 * c' i.2)) z := by
    obtain ⟨z', s⟩ := null.summable bdd hy
    rwa [h.unique (s.prod_fiberwise fun i => ((k i).mul_right (c i)).congr_fun fun _ => by ring)]
  refine ⟨_, _, _, _, null, bdd, fun x => fub (lin_pt C x) (u := fun i => ptC C x (e i) * ψ x)
    (((h1 x).mul_right (ψ x)).congr_fun fun _ => mul_right_comm _ _ _) fun i => ((k1 x).mul_left _).congr_fun (by simp [mul_assoc]), fun l => ?_⟩
  have e1 (a c) (w : A ⊗[PadicAlgCl p] C) : pair l (a ⊗ₜ c * w) = pair (l ∘ₗ LinearMap.mulLeft _ a) w * c := by
    induction w with
    | zero => simp
    | tmul _ _ => simp; ring
    | add _ _ a b => simp only [mul_add, add_mul, map_add, a, b]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : A →ₗ[PadicAlgCl p] C, ∀ a, Λ a = pair l (a ⊗ₜ 1 * w) :=
    ⟨pair l ∘ₗ LinearMap.mulRight _ w ∘ₗ (TensorProduct.mk _ A C).flip 1, fun _ => rfl⟩
  have e2 (v) : pair l (v * w) = pair Λ v := by
    induction v with
    | zero => simp
    | tmul _ _ => simp [hΛ, e1]
    | add _ _ a b => simp only [add_mul, map_add, a, b]
  rw [e2]
  exact fub (hf l) (h2 Λ) fun i => by simpa [hΛ, e1] using k2 (l ∘ₗ LinearMap.mulLeft _ (f (e i)))

end ArtinSoluble.D.BoundaryPointRing
