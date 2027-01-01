import ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroups.IntegralForms
import Functoriality.SmallRank.Assembly.TensorProduct.CoreHypotheses
import Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.ConjugatePlaces
import Functoriality.SmallRank.AutomorphicForms.WeightCongruences.AdicWeight
import Functoriality.SmallRank.PadicGroups.ParahoricTypes.SphericalHeckeOperators
set_option autoImplicit false
open scoped Matrix Classical Topology DefiniteUnitaryGroup UnitaryBaseChange
open NumberField Finset
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ LocalUnitarySubgroup₂ prG splitPlaceProjection act)
open AutomorphyLiftingStatement (conjPlace)
noncomputable section
namespace ArtinGaloisProofs.SplitPlaceHeckeEigenvalues

theorem reps_conv {G : Type} [Group G] (K : Subgroup G) {t t' : G} {J : Finset G} {k1 k2 : G} (h1 : k1 ∈ K)
    (h2 : k2 ∈ K) (e : t = k1 * t' * k2) (h : DefiniteUnitaryGroup.IsReps K t J) : DefiniteUnitaryGroup.IsReps K t' J := by
  refine ⟨fun j hj => ?_, fun u hu v hv => ?_⟩
  · obtain ⟨u, hu, v, hv, rfl⟩ := h.1 j hj
    exact ⟨u * k1, mul_mem hu h1, k2 * v, mul_mem h2 hv, by rw [e]; group⟩
  · have e2 : u * t' * v = (u * k1⁻¹) * t * (k2⁻¹ * v) := by rw [e]; group
    rw [e2]
    exact h.2 _ (mul_mem hu (inv_mem h1)) _ (mul_mem (inv_mem h2) hv)

section loc
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}

theorem heckeElement_eq_cocharacter₂ (j : ℕ) : UnitaryTraceFormula.tk w N j = SymplecticTransfer.tμ N w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.FirstIndices₂ N j)) := by
  unfold UnitaryTraceFormula.tk; congr 1; funext a; simp [LocalHarmonicAnalysis.Sph.ind, UnitarySimilitudeShimura.HeckePolynomialTransfer.FirstIndices₂]

theorem dn_eq {j : ℕ} (hj : j ≤ N) : ((SymplecticTransfer.δnh w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N j)) : ℝ) : ℂ) =
    (SymplecticTransfer.qv w : ℂ) ^ (((j * (N - j) : ℕ) : ℂ) / 2) := by
  have q0 := SymplecticTransfer.residueCard_pos₃ (v := w)
  have key : SymplecticTransfer.δnh w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N j)) = SymplecticTransfer.qv w ^ ((j : ℝ) * ((N : ℝ) - j) / 2) := by
    rw [SymplecticTransfer.δnh, ← Real.rpow_sum_of_pos q0]
    congr 1
    have s := UnitarySimilitudeShimura.HeckePolynomialTransfer.sum_lastIndices_mul_two hj
    have c := UnitarySimilitudeShimura.HeckePolynomialTransfer.card_Lj hj
    have e1 : ∑ i : Fin N, -(((N : ℝ) - 1) / 2 - ((i : ℕ) : ℝ)) * ((LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N j) i : ℤ) : ℝ) =
        ∑ i ∈ UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N j, (((i : ℕ) : ℝ) - ((N : ℝ) - 1) / 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N j)]
      have a1 : univ.filter (· ∈ UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N j) = UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N j := by ext; simp
      rw [a1, Finset.sum_eq_zero (s := univ.filter (· ∉ UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N j)) (fun i hi => by
        simp only [Finset.mem_filter] at hi; simp [LocalHarmonicAnalysis.Sph.ind, hi.2]), add_zero]
      exact Finset.sum_congr rfl fun i hi => by simp [LocalHarmonicAnalysis.Sph.ind, hi]
    rw [e1, Finset.sum_sub_distrib, Finset.sum_const, c, nsmul_eq_mul]
    linarith
  rw [key, Complex.ofReal_cpow q0.le]
  congr 1
  push_cast [Nat.cast_sub hj]
  ring

theorem cT_eq_ev_ms {j : ℕ} (hj : j ≤ N) (α : Fin N → ℂ) : UnitarySimilitudeShimura.HeckePolynomialTransfer.cT w N α j = UnitaryTraceFormula.ev w N j (AutomorphicRepresentationsGL.ms α) := by
  rw [UnitarySimilitudeShimura.HeckePolynomialTransfer.cT, UnitaryTraceFormula.ev, AutomorphicRepresentationsGL.ms, Finset.esymm_map_val, dn_eq hj]

theorem esymm_inv {j : ℕ} (hj : j ≤ N) (α : Fin N → ℂ) (h0 : ∀ i, α i ≠ 0) :
    (AutomorphicRepresentationsGL.ms α).esymm (N - j) = (∏ i, α i) * ((AutomorphicRepresentationsGL.ms α).map (·⁻¹)).esymm j := by
  rw [AutomorphicRepresentationsGL.ms, Multiset.map_map, Finset.esymm_map_val, Finset.esymm_map_val, Finset.mul_sum]
  refine Finset.sum_nbij' (fun S => Sᶜ) (fun T => Tᶜ) (fun S hS => ?_) (fun T hT => ?_)
    (fun S _ => compl_compl S) (fun T _ => compl_compl T) (fun S hS => ?_)
  · rw [Finset.mem_powersetCard] at hS ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_compl, hS.2, Fintype.card_fin]; omega
  · rw [Finset.mem_powersetCard] at hT ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_compl, hT.2, Fintype.card_fin]
  · rw [← Finset.prod_mul_prod_compl S α, mul_assoc]
    simp only [Function.comp_apply]
    rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun i _ => mul_inv_cancel₀ (h0 i)), Finset.prod_const_one,
      mul_one]
end loc

end ArtinGaloisProofs.SplitPlaceHeckeEigenvalues
