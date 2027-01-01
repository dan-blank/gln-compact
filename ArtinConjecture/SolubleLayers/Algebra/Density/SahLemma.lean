import ArtinConjecture.SolubleLayers.Algebra.Density.Defs
namespace ArtinSoluble.Density

section ring
variable {R G V : Type} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
  {ρ : Representation R G V} {h : G → V} {H : Subgroup G}

theorem cocycle_one (hh : ∀ a b, h (a * b) = h a + ρ a (h b)) : h 1 = 0 := by
  simpa using hh 1 1

theorem cocycle_conj (hh : ∀ a b, h (a * b) = h a + ρ a (h b)) {γ : G} (hγ : ρ γ = 1) (g : G) :
    h (g * γ * g⁻¹) = ρ g (h γ) := by
  have h1 := hh g g⁻¹
  rw [mul_inv_cancel, cocycle_one hh] at h1
  rw [hh, hh, map_mul, hγ, mul_one, add_right_comm, ← h1, zero_add]

theorem sahLemmaHypotheses_identity (hh : ∀ a b, h (a * b) = h a + ρ a (h b)) {z g : G}
    (h1 : ρ (z * g * z⁻¹ * g⁻¹) = 1) (h0 : h (z * g * z⁻¹ * g⁻¹) = 0) :
    ρ z (h g) - h g = ρ g (h z) - h z := by
  have e := hh (z * g * z⁻¹ * g⁻¹) (g * z)
  rw [h1, h0, show z * g * z⁻¹ * g⁻¹ * (g * z) = z * g by group, hh, hh] at e
  simp only [Module.End.one_apply, zero_add] at e
  rw [sub_eq_sub_iff_add_eq_add, add_comm, e, add_comm]

theorem sah_cocycle_eq_coboundary (hH : ∀ γ ∈ H, ρ γ = 1) {z : G} (hz : ∀ g, z * g * z⁻¹ * g⁻¹ ∈ H)
    (hu : IsUnit (ρ z - 1)) (hh : ∀ a b, h (a * b) = h a + ρ a (h b)) (h0 : ∀ γ ∈ H, h γ = 0) :
    ∃ v, ∀ g, h g = ρ g v - v := by
  have hb := (Module.End.isUnit_iff _).1 hu
  obtain ⟨v, hv⟩ := hb.2 (h z)
  refine ⟨v, fun g => hb.1 ?_⟩
  have hc : ρ z (ρ g v) = ρ g (ρ z v) := by
    have : ρ (z * g) = ρ (g * z) := by
      rw [← show z * g * z⁻¹ * g⁻¹ * (g * z) = z * g by group, map_mul, hH _ (hz g), one_mul]
    simpa using congr($this v)
  simp only [LinearMap.sub_apply, Module.End.one_apply] at hv ⊢
  rw [sahLemmaHypotheses_identity hh (hH _ (hz g)) (h0 _ (hz g)), ← hv, map_sub, map_sub, hc]
  abel

end ring

variable {κ G V V' : Type} [Field κ] [Group G] [AddCommGroup V] [Module κ V]
  [AddCommGroup V'] [Module κ V'] {ρ : Representation κ G V} {ρ' : Representation κ G V'}
  {h : G → V} {h' : G → V'} {H : Subgroup G}

theorem isUnit_sub_one_of_scalar {z : G} {ζ : κ} (hz : ∀ v, ρ z v = ζ • v) (hζ : ζ ≠ 1) :
    IsUnit (ρ z - 1) := by
  have : ρ z - 1 = algebraMap κ _ (ζ - 1) := by ext v; simp [hz]
  exact this ▸ (sub_ne_zero.2 hζ).isUnit.map _

theorem SahLemmaHypotheses.cocycle_mul (S : SahLemmaHypotheses ρ H) (hh : ∀ a b, h (a * b) = h a + ρ a (h b)) {γ : G} (hγ : γ ∈ H)
    (g : G) : h (γ * g) = h γ + h g := by
  rw [hh, S.trivial γ hγ]; rfl

theorem SahLemmaHypotheses.exists_ne_zero (S : SahLemmaHypotheses ρ H) (hh : ∀ a b, h (a * b) = h a + ρ a (h b))
    (h0 : ¬ ∃ v, ∀ g, h g = ρ g v - v) {ℓ : V →ₗ[κ] κ} (hℓ : ℓ ≠ 0) : ∃ γ ∈ H, ℓ (h γ) ≠ 0 := by
  by_contra! hc
  obtain ⟨z, hz, hu⟩ := S.central
  refine h0 (sah_cocycle_eq_coboundary S.trivial hz hu hh fun γ hγ => ?_)
  have : ℓ ∘ₗ LinearMap.applyₗ (h γ) = 0 := LinearMap.ext_on_range S.span_eq_top fun g => by
    simpa [cocycle_conj hh (S.trivial γ hγ)] using hc _ (S.normal.conj_mem γ hγ g)
  obtain ⟨v, hv⟩ : ∃ v, ℓ v ≠ 0 := DFunLike.ne_iff.1 hℓ
  refine (Module.forall_dual_apply_eq_zero_iff κ _).1 fun m => ?_
  simpa [hv] using congr($this (m.smulRight v))

theorem SahLemmaHypotheses.exists_two_ne_zero (h2 : (2 : κ) ≠ 0) (S : SahLemmaHypotheses ρ H) (S' : SahLemmaHypotheses ρ' H)
    (hh : ∀ a b, h (a * b) = h a + ρ a (h b)) (hh' : ∀ a b, h' (a * b) = h' a + ρ' a (h' b))
    (h0 : ¬ ∃ v, ∀ g, h g = ρ g v - v) (h0' : ¬ ∃ v, ∀ g, h' g = ρ' g v - v)
    {ℓ : V →ₗ[κ] κ} {ℓ' : V' →ₗ[κ] κ} (hℓ : ℓ ≠ 0) (hℓ' : ℓ' ≠ 0) (g : G) :
    ∃ γ ∈ H, ℓ (h (γ * g)) ≠ 0 ∧ ℓ' (h' (γ * g)) ≠ 0 := by
  obtain ⟨γ, hγ, ha, hb⟩ : ∃ γ ∈ H, ℓ (h γ) ≠ 0 ∧ ℓ' (h' γ) ≠ 0 := by
    obtain ⟨x, hx, ax⟩ := S.exists_ne_zero hh h0 hℓ
    obtain ⟨y, hy, ay⟩ := S'.exists_ne_zero hh' h0' hℓ'
    by_cases bx : ℓ' (h' x) = 0
    · by_cases cy : ℓ (h y) = 0
      · exact ⟨x * y, mul_mem hx hy, by simpa [S.cocycle_mul hh hx, cy],
          by simpa [S'.cocycle_mul hh' hx, bx]⟩
      · exact ⟨y, hy, cy, ay⟩
    · exact ⟨x, hx, ax, bx⟩
  simp only [← mul_ne_zero_iff]
  by_contra! hc
  have e0 := hc 1 (one_mem _)
  have e1 := hc γ hγ
  have e2 := hc (γ * γ) (mul_mem hγ hγ)
  simp only [one_mul, mul_assoc, S.cocycle_mul hh hγ, S'.cocycle_mul hh' hγ, map_add] at e0 e1 e2
  exact mul_ne_zero h2 (mul_ne_zero ha hb) (by linear_combination e0 - 2 * e1 + e2)

end ArtinSoluble.Density
