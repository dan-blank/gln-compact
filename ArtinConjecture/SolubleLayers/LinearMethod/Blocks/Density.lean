import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Density.ArtinianBlocks
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.EdgeFilters
import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundedSubrings
import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundaryNeighbourhoods
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk
open Chars
variable {p : ℕ} [Fact p.Prime] {C A G V κ : Type} [Fintype V] [Fintype κ]
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  [NormedAlgebra C A] [IsScalarTower (PadicAlgCl p) C A] [IsLocalRing A] [FiniteDimensional C A]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G] {Z : Set (Chars G C)}

section
variable {K : κ → PField p} [∀ a, FiniteDimensional ℚ_[p] (K a)] [∀ a, HasQuad (K a)] {δ : ∀ a, Chars G C → (K a)ˣ →ₜ* Aˣ}
  {P Q : ∀ χ, (∀ a, H (δ a χ)) → A}

theorem PolyOn.add (h : PolyOn δ Z P) (k : PolyOn δ Z Q) : PolyOn δ Z fun χ v => P χ v + Q χ v :=
  fun U hU χ m => Red.IsPolyAt.comb hU (h U hU χ m) (k U hU χ m) 1 1 0 fun _ _ => by ring
theorem PolyOn.mul (h : PolyOn δ Z P) (k : PolyOn δ Z Q) : PolyOn δ Z fun χ v => P χ v * Q χ v :=
  fun U hU χ m => Red.IsPolyAt.comb hU (h U hU χ m) (k U hU χ m) 0 0 1 fun _ _ => by ring

end

variable {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)] [∀ v, HasQuad (K v)] {ι : V → Type} [∀ v, Fintype (ι v)]
  {η : ∀ v, ι v → (K v)ˣ →ₜ* Aˣ} {φ : ∀ v, (K v)ˣ →ₜ* G} {F : ∀ v, Frame (K v)}

variable (C) in
structure Distinct (η : ∀ v, ι v → (K v)ˣ →ₜ* Aˣ) : Prop where
  wt_eq : ∀ v (σ : Emb p (K v)), ∃ c : C, ∀ i, wt (η v i) σ = algebraMap C A c
  ne : ∀ v, Pairwise fun i j => ∃ u, IsUnit ((η v i u : A) - η v j u)

theorem Distinct.exists_red (h : Distinct C η) : ∃ (f : A →ₐ[C] C) (η' : ∀ v, ι v → Chars (K v)ˣ C), (∀ a, IsUnit a ↔ f a ≠ 0) ∧
    (∀ v i, Spec (f : A →+* C) (η v i) (η' v i)) ∧ (∀ v, (η' v).Injective) ∧ ∀ v i j (σ : Emb p (K v)), wt (η' v i) σ = wt (η' v j) σ := by
  obtain ⟨f, hf⟩ := Red.exists_res C A
  have this v i : ∃ η', Spec (f : A →+* C) (η v i) η' := ⟨_, ((Red.lin p f).isHom (Red.cont p f.toLinearMap)).spec _⟩
  choose η' s using this
  refine ⟨f, η', hf, s, fun v i j e => (h.ne v).eq fun ⟨u, k⟩ => (k.map (f : A →+* C)).ne_zero ?_, fun v i j σ => ?_⟩
  · rw [map_sub, (s v i).eq, (s v j).eq, e, sub_self]
  · obtain ⟨c, e⟩ := h.wt_eq v σ
    rw [(s v i).wt_eq (Red.lin p f), (s v j).wt_eq (Red.lin p f), e, e]

theorem density_bd_at (hp : p ≠ 2) (B : ∀ v, Bd₀ (F v)) (hφ : Full φ) (hη : Distinct C η) {E : Edge p G} (hE : ∀ v, IsLocal E (φ v))
    {Y} (hY : Y ∈ E.near C) : ∀ᶠ r in 𝓝[<] (1 : ℝ),
      ∀ (Z : Set (Chars G C)) P χ, Red.IsPolyAt (fun a : Σ v, ι v × Emb p (K v) => twist (η a.1 a.2.1) (φ a.1)) P (ball C .univ r) Z χ →
      χ ∈ ball C .univ r → (∀ χ ∈ Z, χ ∈ Y → ∀ x : ∀ a : Σ v, ι v × Emb p (K v), H (twist (η a.1 a.2.1) (φ a.1) χ),
        (∀ a, x a ∈ Submodule.span A ((B a.1).h _ '' cmType (K a.1) (side a.2.2))) → P χ x = 0) →
      (∀ v i, AvoidsH2Collisions (twist (η v i) (φ v) χ)) → ∀ x, P χ x = 0 := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have : IsScalarTower ℚ_[p] (PadicAlgCl p) C := .of_algebraMap_eq' rfl
  obtain ⟨f, η', hf, sp, inj, we⟩ := hη.exists_red
  obtain ⟨z⟩ : Nonempty (Roots p C) := inferInstance
  have this v : ∃ δ : Chars (K v)ˣ C, ∀ i (σ : Emb p (K v)), wt (η' v i) σ = wt δ σ :=
    (isEmpty_or_nonempty (ι v)).elim (fun _ => ⟨1, isEmptyElim⟩) fun ⟨j⟩ => ⟨_, (we v · j)⟩
  choose δ hδ using this
  obtain ⟨χ₀, w⟩ := Red.exists_int hφ δ
  obtain ⟨r, r0, r1, m₀⟩ := exists_ball χ₀
  have aff := affinoid_ball (C := C) (G := G) r1
  obtain ⟨n, hn⟩ := eventually_atTop.1 (((E.far_of_near z ((eventually_mem_set.2 hY).and (eventually_all.2 fun v => eventually_all.2 fun i =>
    (hE v).near (C := C) (η v i) (B v).c))).affinoid aff).and (eventually_all.2 fun v => eventually_all.2 fun i =>
    ((hE v).level hp z (η' v i) (tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 (StrictBoundaryNorm.nil (η' v i) (d := StrictBoundaryNorm.gen _) (StrictBoundaryNorm.gen_lt ..))) (B v).c).affinoid aff))
  obtain ⟨near, lev⟩ := hn (2 * n) (by omega)
  refine (Red.reduce hp hf hφ F sp inj we (E.θ z (2 * n) * χ₀) (fun v i σ => ?_) r0 0).mono fun _ R Z P χ hP mχ h => R Z P χ hP mχ fun χ m b k c => ?_
  · rw [show twist (η' v i) (φ v) (E.θ z (2 * n) * χ₀) = pull (φ v) (E.θ z (2 * n)) * twist (η' v i) (φ v) χ₀ from ext_val (by simp [mul_left_comm]),
      wt_mul, wt_of_finOrder _ ((pull (φ v)).isOfFinOrder (E.isOfFinOrder_θ z _)), zero_add, twist, wt_mul, hδ, ← wt_mul]
    exact w v σ
  obtain ⟨ψ, e⟩ : ∃ ψ, E.θ z (2 * n) * ψ = χ := mul_left_surjective _ χ
  replace b : ψ ∈ ball C .univ r := by simpa [← e] using mul_mem_ball r1 b m₀
  replace near := near (even_two_mul n) ψ b
  replace lev v i := lev v i (even_two_mul n) ψ b (twist (η' v i) (φ v) χ) (by rw [e]; simp [mul_comm])
  rw [e] at near
  suffices ∀ a : Σ v, ι v × Emb p (K v), ∃ x ∈ Submodule.span A ((B a.1).h _ '' cmType (K a.1) (side a.2.2)),
      (Red.spec_twist (sp a.1 a.2.1) (φ a.1) χ).map x = c a • (F a.1).exp _ a.2.2 by
    choose x a b using this
    exact ⟨x, h χ m near.1 x a, b⟩
  rintro ⟨v, i, σ⟩
  obtain ⟨_, μ⟩ := (B v).exp_eq (t := side σ) (lev v i).1 (lev v i).2 fun σ _ => (k v i σ).imp fun _ => id
  obtain ⟨M, -, e⟩ := μ (f := .id C) _ continuous_id (fun _ => rfl) fun _ _ => rfl
  have o : σ ∈ cmType (K v) (side σ) := by simp [cmType]
  refine ⟨algebraMap C A (c ⟨v, i, σ⟩) • ∑ τ, algebraMap C A (M ⟨σ, o⟩ τ) • (B v).h _ τ.1,
    Submodule.smul_mem _ _ (sum_mem fun τ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, τ.2, rfl⟩)), ?_⟩
  simp only [map_smulₛₗ, map_sum, e ⟨σ, o⟩, RingHom.coe_coe, f.commutes, Algebra.algebraMap_self_apply,
    (B v).map_h (Red.spec_twist (sp v i) (φ v) χ) (near.2 v i _ (by simp [Algebra.smul_def, mul_comm]))]

theorem density_bd (hp : p ≠ 2) (B : ∀ v, Bd₀ (F v)) (hφ : Full φ) (hη : Distinct C η) {E : Edge p G} (hE : ∀ v, IsLocal E (φ v)) {P}
    (hP : PolyOn (fun a : Σ v, ι v × Emb p (K v) => twist (η a.1 a.2.1) (φ a.1)) Z P)
    (h : ∀ᶠ χ in E.near C, χ ∈ Z → ∀ x : ∀ a : Σ v, ι v × Emb p (K v), H (twist (η a.1 a.2.1) (φ a.1) χ),
      (∀ a, x a ∈ Submodule.span A ((B a.1).h _ '' cmType (K a.1) (side a.2.2))) → P χ x = 0) :
    ∀ χ ∈ Z, (∀ v i, Off (twist (η v i) (φ v) χ)) → ∀ x, P χ x = 0 := fun χ m o =>
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  let ⟨_, ⟨_, r1, mχ⟩, R⟩ := ((Red.large χ).and (density_bd_at hp B hφ hη hE h)).exists
  R Z P χ (hP _ (affinoid_ball r1) χ ⟨m, mχ⟩) mχ (fun _ m k => k m) fun v i => (o v i).2

end ArtinSoluble.L.Blk
