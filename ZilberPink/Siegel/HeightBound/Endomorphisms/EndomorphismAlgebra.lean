import ZilberPink.Siegel.HeightBound.Endomorphisms.TensorTrace
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.G
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem map_mem_of_mem_realSpan {𝔩 : Lie g} (f : Mat g ℝ →ₗ[ℝ] Mat g ℝ) (U : Submodule ℝ (Mat g ℝ)) (h : ∀ A ∈ 𝔩, f (toR A) ∈ U) :
    ∀ Y ∈ rs 𝔩, f Y ∈ U := fun _ hy =>
  (Submodule.span_le (p := U.comap f)).2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hy
theorem commutator_mem_of_mem_realSpan {𝔩 : Lie g} {x : Mat g ℝ} {U : Submodule ℝ (Mat g ℝ)} (h : ∀ A ∈ 𝔩, x * toR A - toR A * x ∈ U) :
    ∀ Y ∈ rs 𝔩, x * Y - Y * x ∈ U := map_mem_of_mem_realSpan (LinearMap.mulLeft ℝ x - LinearMap.mulRight ℝ x) U h
theorem realSpan_adjoint_mem {α : Sp g} {𝔩 𝔩' : Lie g} (h : ∀ A ∈ 𝔩, AdR ℚ α A ∈ 𝔩') : ∀ Y ∈ rs 𝔩, AdR ℝ α Y ∈ rs 𝔩' :=
  map_mem_of_mem_realSpan (LinearMap.mulRight ℝ (spR ℝ α⁻¹) ∘ₗ LinearMap.mulLeft ℝ (spR ℝ α)) _ fun A hA => by
    have := ratMatrixToReal_mem_realSpan (h A hA)
    have e : ∀ β : Sp g, toR (spR ℚ β) = spR ℝ β := fun β => toR_toQ_eq_map_intCast β.1
    rwa [AdR, ratMatrixToReal_mul, ratMatrixToReal_mul, e, e] at this
theorem isSymplecticLie_commutator₂ {R : Type} [CommRing R] {x y : Mat g R} (h : IsSymplecticLie x) (k : IsSymplecticLie y) : IsSymplecticLie (x * y - y * x) := by
  simp only [IsSymplecticLie, transpose_sub, transpose_mul] at h k ⊢
  linear_combination (norm := noncomm_ring) yᵀ * h - k * x - xᵀ * k + h * y
theorem jac {𝔫 K : Lie g} {x : Mat g ℚ}
    (pf : ∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A})
    (h : ∀ a ∈ 𝔫, x * a - a * x ∈ K.normalizer) (le : 𝔫 ≤ K) : ∀ y ∈ 𝔫, x * y - y * x ∈ K := fun y hy =>
  (Submodule.span_le (p := K.toSubmodule.comap (LinearMap.mulLeft ℚ x - LinearMap.mulRight ℚ x))).2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have := sub_mem ((LieSubalgebra.mem_normalizer_iff _ _).1 (h a ha) b (le hb))
      ((LieSubalgebra.mem_normalizer_iff _ _).1 (h b hb) a (le ha))
    change x * _ - _ * x ∈ K
    convert this using 1
    simp only [Ring.lie_def]; noncomm_ring) (pf y hy)

theorem core (l1 : L1) (l2 : L2) (l3 : L3) (l4 : L4) (l12 : LieTransportOfStructure) {G : Type} [Group G] {ρ : Bool → G →* Sp g} {𝒯}
    (F : Fam ρ 𝒯) (𝔪 : Lie g) {s} (hs : s ∈ 𝒯) (hm : cx (s false) ∈ rs 𝔪) : ∃ 𝔫 : Lie g,
    (∀ Y, Y ∈ rs 𝔫 ↔ IsSymplecticLie Y ∧ ∀ γ, AdR ℝ (ρ false γ) Y ∈ rs 𝔪) ∧ ∀ t ∈ 𝒯, Nor 𝔫 (t false) := by
  have ex : ∀ γ, ∃ 𝔩 : Lie g, ∀ Y, Y ∈ rs 𝔩 ↔ AdR ℝ (ρ false γ) Y ∈ rs 𝔪 := fun γ => by
    obtain ⟨𝔩, h⟩ := (l12 g _ ((l2 g).2.1 (ρ false γ)⁻¹).1).1 𝔪
    refine ⟨𝔩, fun Y => ⟨realSpan_adjoint_mem (fun A hA => (mem_iff_adjointAction_mem_of_conjugate h _).2 (by rwa [adjointAction_inv_adjointAction])) Y, fun hY => ?_⟩⟩
    have := realSpan_adjoint_mem (fun A hA => (mem_iff_adjointAction_mem_of_conjugate h A).1 hA) _ hY
    rwa [adjointAction_inv_adjointAction] at this
  choose f hf using ex
  obtain ⟨𝔰, s1, s2⟩ := (l4 g).2.1
  have mem : ∀ Y, Y ∈ rs (sInf (insert 𝔰 (Set.range f))) ↔ IsSymplecticLie Y ∧ ∀ γ, AdR ℝ (ρ false γ) Y ∈ rs 𝔪 := fun Y => by
    rw [(l4 g).1]
    simp only [Submodule.mem_iInf, Set.forall_mem_insert, Set.forall_mem_range, s2, hf]
  refine ⟨_, mem, fun t ht => ⟨F.mem t ht _, fun A hA => (s1 A).1 ((SetLike.le_def.1 (sInf_le (Set.mem_insert _ _))) hA), fun A hA => ?_⟩⟩
  generalize sInf (insert 𝔰 (Set.range f)) = 𝔫 at *
  obtain ⟨Z, z1, z2⟩ := F.split false
  have st : ∀ γ, ∀ x ∈ rs 𝔫, AdR ℝ (ρ false γ) x ∈ rs 𝔫 := fun γ x hx =>
    (mem _).2 ⟨isSymplecticLie_AdR _ _ ((mem x).1 hx).1, fun δ => by rw [← adjointAction_mul, ← map_mul]; exact ((mem x).1 hx).2 _⟩
  have le : ∀ x ∈ rs 𝔫, x ∈ rs 𝔪 := fun x hx => by
    have := ((mem x).1 hx).2 1
    rwa [map_one, adjointAction_one] at this
  have e : ∀ x, Z * x - x * Z = (cx (s false) * x - x * cx (s false)) -
      ((cx (s false) - Z) * x - x * (cx (s false) - Z)) := fun x => by noncomm_ring
  have hx := ratMatrixToReal_mem_realSpan hA
  have hZ : Z * toR A - toR A * Z ∈ rs 𝔫 := (mem _).2 ⟨by
    rw [e]
    exact isSymplecticLie_sub₂ (isSymplecticLie_commutator₂ ((l1 g).1 _ (F.mem s hs _)).2.1 ((mem _).1 hx).1) ((mem _).1 (z2 _ st s hs _ hx)).1,
    fun γ => by
    rw [adjointAction_map_sub, adjointAction_map_mul, adjointAction_map_mul, z1, e]
    exact sub_mem (((l3 g).2.2 𝔪).2.2.1 _ hm _ (le _ (st γ _ hx))) (le _ (z2 _ st s hs _ (st γ _ hx)))⟩
  convert add_mem hZ (z2 _ st t ht _ hx) using 1
  noncomm_ring

end SiegelZilberPink.SiegelHeightBound.G
