import ArtinConjecture.SolubleLayers.BoundaryPoints.Layers.Basic
import ArtinConjecture.SolubleLayers.BoundaryPoints.Tori

noncomputable section
namespace ArtinSoluble.D.LayerAuxiliary
open Lines Matrix Filter
variable {p : ℕ} [hp : Fact p.Prime] {D : Fields p} {Y : Fam D} (L : D.TotallyRealLayer) {g h y : 𝔾 p} {q : Marked p}

theorem N_K (n : h ∈ Y.N) : h ∈ D.K := D.K_fixed h n.1
theorem N_Ω (n : h ∈ Y.N) : h ∈ D.Ω := D.Ω_fixed h n.1

theorem mem_N (h : D.GK) : ↑h ∈ Y.N ↔ toAbsoluteGalois p h = 1 ∧ Y.ρ h = 1 :=
  and_congr_right' Subtype.val_injective.mem_set_image

theorem N_conj (hg : g ∈ D.K) (n : h ∈ Y.N) : g * h * g⁻¹ ∈ Y.N := by
  obtain ⟨a, x, b, rfl⟩ := n
  exact ⟨(toAbsoluteGalois p).toMonoidHom.normal_ker.conj_mem _ a g, _, (MonoidHom.normal_ker Y.ρ).conj_mem x b ⟨g, hg⟩, rfl⟩

theorem N_θ (n : h ∈ Y.N) : D.g₀ * h * D.g₀⁻¹ ∈ Y.N := by
  have k := ((isConj D).conj h).2 (N_K n)
  refine (mem_N ⟨_, k⟩).2 ⟨(toAbsoluteGalois p).toMonoidHom.normal_ker.conj_mem h n.1 _, Y.isUnit_pol.mul_left_cancel ?_⟩
  simpa [((mem_N ⟨h, N_K n⟩).1 n).2] using Y.pol_eq ⟨h, N_K n⟩ ⟨_, k⟩ rfl

theorem regular_Ω (r : Y.Regular y) : y ∈ D.Ω := by
  obtain ⟨γ, k, h, n, rfl⟩ := r
  exact D.Ω_galois.conj_mem γ (D.K_le_F k) _ (mul_mem (N_Ω n) D.g₀_mem)

theorem regular_mem (r : Y.Regular y) : y * D.g₀⁻¹ ∈ L.K := by
  refine mem_K L ?_ (mul_mem (regular_Ω r) (inv_mem D.g₀_mem))
  obtain ⟨γ, k, h, n, rfl⟩ := r
  simpa [mul_assoc] using mul_mem (mul_mem k (N_K n)) (((isConj D).conj _).2 (inv_mem k))

theorem split_of_isProbe (h : Y.IsTestPrime q) : q.w.Split D.K L.K := by
  obtain ⟨y, r, -, e⟩ := h.frob
  exact h.std.toIsOver.D_le L.K.isClosed (mem_K L h.std.isTau.1.2 (D.Ω_fixed _ (h.std.moving.toAbsoluteGalois_eq_one_of_mem_inertia h.std.isTau.1.1)))
    (mem_K L h.std.isFrob.1 (e ▸ mul_mem (regular_Ω r) (regular_Ω r)))

theorem isStd_of_isProbe (h : Y.IsTestPrime q) : IsStd L.K q := ⟨h.std.toIsDeep.of_split L.le (split_of_isProbe L h), h.std.tame⟩

theorem exists_sq_eq_of_isProbe (h : Y.IsTestPrime q) : ∃ y ∈ q.w.D, y * D.g₀⁻¹ ∈ L.K ∧ eps p y = -1 ∧ q.φ = y * y := by
  obtain ⟨y, r, f, e⟩ := h.frob
  refine ⟨y, Place.Aux.frob_mem f, regular_mem L r, ?_, e⟩
  obtain ⟨γ, k, h, n, rfl⟩ := r
  simp [eps_eq_one_of_toGQ_eq_one n.1, D.eps_g₀]

variable {R : Type} [CommRing R] {f : Y.𝕋 →+* R}

end ArtinSoluble.D.LayerAuxiliary
