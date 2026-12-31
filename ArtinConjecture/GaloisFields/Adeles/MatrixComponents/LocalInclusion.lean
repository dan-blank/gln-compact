import ArtinConjecture.GaloisFields.AutomorphicForms.WhittakerCoefficients.LeftEquivariance
import ArtinConjecture.GaloisFields.Statements.TensorProductTheorem.UnramifiedFactorization
import ArtinConjecture.GaloisFields.AutomorphicForms.ApproximateIdentity.LevelSubgroupTopology
set_option autoImplicit false
open NumberField MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.OnePlaceWhittakerTranslate
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs
open scoped Classical

section gen
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem continuous_and_rational_invariant_of_mem_span {n : ℕ} {f φ : RamanujanSelberg.G k n → ℂ} (h : φ ∈ ArtinGalois.Aut.SatakeSpan f) :
    Continuous φ ∧ ∀ (a : RationalGeneralLinear k n) g, φ (a.1 * g) = φ g := by
  unfold ArtinGalois.Aut.SatakeSpan at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨-, hc, -⟩ := hx
    refine ⟨hc.cont, fun a g => ?_⟩
    obtain ⟨γ, hγ⟩ := a.2
    rw [← hγ]; exact hc.inv γ g
  | zero => exact ⟨continuous_const, fun _ _ => rfl⟩
  | add x y _ _ hx hy => exact ⟨hx.1.add hy.1, fun a g => by simp only [Pi.add_apply, hx.2, hy.2]⟩
  | smul c x _ hx => exact ⟨hx.1.const_smul c, fun a g => by simp only [Pi.smul_apply, smul_eq_mul, hx.2]⟩

theorem comm_fin {u w : RamanujanSelberg.Pl k} (h : u ≠ w) (a : GL (Fin r) (u.adicCompletion k))
    (b : GL (Fin r) (w.adicCompletion k)) : RamanujanSelberg.finitePlaceEmbedding u a * RamanujanSelberg.finitePlaceEmbedding w b = RamanujanSelberg.finitePlaceEmbedding w b * RamanujanSelberg.finitePlaceEmbedding u a :=
  ArtinGaloisProofs.SpectralSesquilinearForm.comm_j (ArtinGaloisProofs.SpectralMeasureRelations.cpt_jFin_ne h.symm a) b

end gen

section fld
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {N : ℕ}
open ArtinGalois.PW ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.TensorProductFactorisation

theorem exists_eq_or_eq_conjOf_of_mem_placesAbove {E₀ : Finset (places k).V} {w : RamanujanSelberg.Pl k} (hw : w ∈ FinitePlacesOver E₀) : ∃ v ∈ E₀, w = v.1 ∨ w = conjOf v.1 := by
  unfold FinitePlacesOver at hw
  rcases Finset.mem_union.1 hw with h | h <;> obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h
  · exact ⟨v, hv, Or.inl rfl⟩
  · exact ⟨v, hv, Or.inr rfl⟩

theorem good_sum_local_rightTranslate (E₀ : Finset (places k).V) (φ : RamanujanSelberg.G k N → ℂ) (hφ : IsKFiniteUnramifiedOff E₀ φ) (w : RamanujanSelberg.Pl k) (hw : w ∈ FinitePlacesOver E₀)
    {m : ℕ} (c : Fin m → ℂ) (y : Fin m → GL (Fin N) (w.adicCompletion k)) :
    IsKFiniteUnramifiedOff E₀ (fun x => ∑ l, c l * φ (x * RamanujanSelberg.finitePlaceEmbedding w (y l))) := by
  obtain ⟨hK, hO, hE⟩ := hφ
  have hwE := exists_eq_or_eq_conjOf_of_mem_placesAbove hw
  refine ⟨?_, ?_, ?_⟩
  · intro p
    let L : (RamanujanSelberg.G k N → ℂ) →ₗ[ℂ] (RamanujanSelberg.G k N → ℂ) :=
      { toFun := fun f x => ∑ l, c l * f (x * RamanujanSelberg.finitePlaceEmbedding w (y l))
        map_add' := by intro f g; funext x; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := by
          intro a f; funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring }
    have := hK p
    refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_ : _ ≤ (Submodule.span ℂ {f : RamanujanSelberg.G k N → ℂ |
      ∃ u : GL (Fin N) ℂ, (u : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
        f = fun x => φ (x * complexPlaceInclusion₂ p u)}).map L)
    rintro f ⟨u, hu, rfl⟩
    refine ⟨fun x => φ (x * complexPlaceInclusion₂ p u), Submodule.subset_span ⟨u, hu, rfl⟩, ?_⟩
    funext x
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_assoc, mul_assoc, ArtinGaloisProofs.SpectralSesquilinearForm.comm_j (ArtinGaloisProofs.AdelicApproximationCoords.component_complexEmbedding w p u)]
  · intro u hu x hx z
    have hne : u ≠ w := by
      obtain ⟨v, hv, h | h⟩ := hwE <;> rw [h]
      · exact (hu v hv).1
      · exact (hu v hv).2
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_assoc, comm_fin hne, ← mul_assoc, hO u hu x hx]
  · intro v hv w' hw'
    obtain ⟨U, hUo, hU⟩ := hE v hv w' hw'
    by_cases h : w' = w
    · subst h
      refine ⟨⨅ l, U.comap (MulAut.conj (y l)⁻¹).toMonoidHom, ?_, ?_⟩
      · rw [Subgroup.coe_iInf]
        refine isOpen_iInter_of_finite fun l => ?_
        refine hUo.preimage ?_
        show Continuous fun x => (y l)⁻¹ * x * (y l)⁻¹⁻¹
        exact (continuous_const.mul continuous_id).mul continuous_const
      · intro x hx z
        refine Finset.sum_congr rfl fun l _ => ?_
        have hxl : (y l)⁻¹ * x * y l ∈ U := by
          have := Subgroup.mem_iInf.1 hx l
          simpa [MulAut.conj_apply] using this
        have e : x * y l = y l * ((y l)⁻¹ * x * y l) := by group
        rw [mul_assoc, ← map_mul, e, map_mul, ← mul_assoc, hU _ hxl]
    · refine ⟨U, hUo, fun x hx z => Finset.sum_congr rfl fun l _ => ?_⟩
      rw [mul_assoc, comm_fin h, ← mul_assoc, hU x hx]

end fld
end ArtinGaloisProofs.OnePlaceWhittakerTranslate
