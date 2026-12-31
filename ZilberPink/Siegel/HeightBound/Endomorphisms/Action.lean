import ZilberPink.Siegel.HeightBound.Endomorphisms.Orbits
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.G
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem act_mul (l2 : L2) (β α : Sp g) {τ : Pt g} (h : τ ∈ siegel g) : act (β * α).1 τ = act β.1 (act α.1 τ) := by
  obtain ⟨a1, a2, -, a4⟩ := l2 g
  rw [a1, a1, a1, Submonoid.coe_mul, toQ_mul]
  exact ((a4 _ (a2 α).1).2 τ h).2.2 _ (a2 β).1
theorem act_one (l2 : L2) (τ : Pt g) : act (1 : Sp g).1 τ = τ := by
  rw [(l2 g).1, show toQ (1 : Sp g).1 = 1 from symplecticCast_one (R := ℚ)]; exact ((l2 g).2.2.1 τ).1
theorem conjugateHom_apply {G : Type} [Group G] (α : Sp g) (ρ : G →* Sp g) (γ : G) : conjugateHom₂ α ρ γ = α * ρ γ * α⁻¹ := rfl
theorem frac_mono {G : Type} [Group G] {K c c' : ℕ} {p q : G → Prop} (h : ∀ γ, p γ → q γ) (hc : c ≤ c') :
    Frac K c q → Frac K c' p := fun ⟨w, hw⟩ =>
  ⟨w, fun γ => (Set.ncard_le_ncard (fun _ hj => h _ hj) (Set.toFinite _)).trans ((hw γ).trans hc)⟩
theorem small_mono {τ : Pt g} {Y Y' : ℝ} (h : Y ≤ Y') : Small τ Y → Small τ Y' :=
  fun ⟨n, N, a, b, c, d, e⟩ => ⟨n, N, a, b, c, d, e.trans h⟩
theorem up {W : ℝ} (hW : 2 ≤ W) {c c' : ℕ} (h : c ≤ c') : (W + 1) ^ c ≤ W ^ (2 * c') := by
  rw [pow_mul]
  exact (pow_le_pow_left₀ (by linarith) (by nlinarith) c).trans (pow_le_pow_right₀ (by nlinarith) h)
theorem two_exp {Y : ℝ} (h : 2 ≤ Y) : 2 ≤ Real.exp Y := by linarith [Real.add_one_le_exp Y]
theorem exists_eq_one_add_four_smul {x : MatrixTensorSquare₂ g ℤ} (h : DvdEntries 4 (x - 1)) : ∃ z : MatrixTensorSquare₂ g ℤ, x = 1 + 4 • z := by
  choose z hz using h
  refine ⟨of z, eq_add_of_sub_eq' ?_⟩
  ext a b; rw [hz]; simp
theorem linearModFour_adjointTensor_mul {G : Type} [Group G] (σ σ' : G →* Sp g) (h : ∀ γ, Cong 4 (σ γ).1 1) (h' : ∀ γ, Cong 4 (σ' γ).1 1)
    (y : MatrixTensorSquare₂ g ℤ) : LinearModFour fun γ => AdjointTensor (σ γ) * y * AdjointTensor (σ' γ)⁻¹ := fun γ => by
  obtain ⟨p, hp⟩ := exists_eq_one_add_four_smul (dvdEntries_four_adjointTensor_sub_one _ (h γ))
  obtain ⟨q, hq⟩ := exists_eq_one_add_four_smul (dvdEntries_four_adjointTensor_sub_one _ (cong_inv _ (h' γ)))
  refine ⟨(AddMonoidHom.mulRight (1 + 4 • q)).comp (AddMonoidHom.mulLeft p) + AddMonoidHom.mulRight q, fun δ => ?_⟩
  simp only [map_mul, _root_.mul_inv_rev, adjointTensor_mul, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.coe_mulLeft, AddMonoidHom.coe_mulRight]
  rw [hp, hq]
  noncomm_ring

end SiegelZilberPink.SiegelHeightBound.G
