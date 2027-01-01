import ArtinConjecture.GaloisFields.HeckeAlgebras.UnitaryGroup.SphericalEigenvalues
set_option autoImplicit false
open scoped Matrix Classical Topology DefiniteUnitaryGroup UnitaryBaseChange
open NumberField Finset
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ LocalUnitarySubgroup₂ prG splitPlaceProjection act)
open AutomorphyLiftingStatement (conjPlace)
noncomputable section
namespace ArtinGaloisProofs.SplitPlaceHeckeEigenvalues

theorem reps_mul_central {G : Type} [Group G] (K : Subgroup G) {t z : G} (hz : ∀ g, z * g = g * z)
    {J : Finset G} (h : DefiniteUnitaryGroup.IsReps K t J) : DefiniteUnitaryGroup.IsReps K (t * z) (J.image (· * z)) := by
  have e1 : ∀ u v : G, u * (t * z) * v = (u * t * v) * z := fun u v => by
    calc u * (t * z) * v = u * t * (z * v) := by group
      _ = u * t * (v * z) := by rw [hz v]
      _ = (u * t * v) * z := by group
  have hz' : ∀ g, z⁻¹ * g * z = g := fun g => by rw [mul_assoc, ← hz g]; group
  have e2 : ∀ d X : G, (d * z)⁻¹ * (X * z) = d⁻¹ * X := fun d X => by
    rw [mul_inv_rev, show z⁻¹ * d⁻¹ * (X * z) = z⁻¹ * (d⁻¹ * X) * z by group, hz']
  refine ⟨fun j hj => ?_, fun u hu v hv => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨u, hu, v, hv, rfl⟩ := h.1 c hc
    exact ⟨u, hu, v, hv, (e1 u v).symm⟩
  · obtain ⟨c, ⟨hcJ, hcK⟩, huniq⟩ := h.2 u hu v hv
    refine ⟨c * z, ⟨Finset.mem_image_of_mem _ hcJ, by rw [e1, e2]; exact hcK⟩, ?_⟩
    rintro j ⟨hj, hjK⟩
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hj
    rw [e1, e2] at hjK
    rw [huniq c' ⟨hc', hjK⟩]

theorem reps_central {G : Type} [Group G] (K : Subgroup G) {z : G} (hz : ∀ g, z * g = g * z) :
    DefiniteUnitaryGroup.IsReps K z {z} := by
  refine ⟨fun j hj => ⟨1, one_mem _, 1, one_mem _, by rw [Finset.mem_singleton.1 hj]; group⟩,
    fun u hu v hv => ⟨z, ⟨Finset.mem_singleton_self _, ?_⟩, fun j hj => Finset.mem_singleton.1 hj.1⟩⟩
  rw [show z⁻¹ * (u * z * v) = z⁻¹ * (z * u) * v by rw [← hz u]; group]
  simpa using mul_mem hu hv

section loc
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}

theorem z_central (g : GLv (Fin N) w) : UnitaryTraceFormula.tk w N N * g = g * UnitaryTraceFormula.tk w N N := by
  apply Units.ext
  ext a b
  simp [UnitaryTraceFormula.tk, SymplecticTransfer.tμ, SymplecticTransfer.diagonalGL_val, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

theorem tk_inv_mul_tk_eq {i : ℕ} (hi : i ≤ N) :
    (UnitaryTraceFormula.tk w N i)⁻¹ * UnitaryTraceFormula.tk w N N = SymplecticTransfer.tμ N w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N (N - i))) := by
  rw [UnitaryTraceFormula.tk, UnitaryTraceFormula.tk, ← SymplecticTransfer.tμ_neg, ← SymplecticTransfer.tμ_add]
  congr 1
  funext a
  have := a.isLt
  by_cases h : (a : ℕ) < i
  · simp [LocalHarmonicAnalysis.Sph.ind, UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj, h]; omega
  · simp [LocalHarmonicAnalysis.Sph.ind, UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj, h]; omega

theorem lam_eq (α : Fin N → ℂ) : UnitarySimilitudeShimura.HeckePolynomialTransfer.cT w N α N = ∏ i, α i := by
  have hps : powersetCard N (univ : Finset (Fin N)) = {univ} := by
    have := Finset.powersetCard_self (univ : Finset (Fin N))
    simpa using this
  rw [cT_eq_ev_ms le_rfl, UnitaryTraceFormula.ev, AutomorphicRepresentationsGL.ms, Finset.esymm_map_val, hps]
  simp

theorem heckeEigenvalue_sub_eq_prod_mul_inv {i : ℕ} (hi : i ≤ N) (α : Fin N → ℂ) (h0 : ∀ a, α a ≠ 0) :
    UnitarySimilitudeShimura.HeckePolynomialTransfer.cT w N α (N - i) = (∏ a, α a) * UnitaryTraceFormula.ev w N i ((AutomorphicRepresentationsGL.ms α).map (·⁻¹)) := by
  rw [cT_eq_ev_ms (Nat.sub_le N i), UnitaryTraceFormula.ev, UnitaryTraceFormula.ev, esymm_inv hi α h0, show N - (N - i) = i by omega, mul_comm (N - i) i]
  ring
end loc

end ArtinGaloisProofs.SplitPlaceHeckeEigenvalues
