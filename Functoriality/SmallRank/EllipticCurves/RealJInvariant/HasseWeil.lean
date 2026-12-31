import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.TwistAndSplitting
import Functoriality.SmallRank.Statements.EllipticCurves.ComplexMultiplicationModularity
import Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.Main
import Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.FieldTransport
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModels
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SmoothingAverages
import Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.FrobeniusRoots
import Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Functoriality.SmallRank.AutomorphicForms.FieldTransport.NumberFieldModels
open NumberField CharactersWithLocalConditions IsDedekindDomain
open scoped Classical
noncomputable section
namespace TotallyRealModularity.RealJInvariantHasseWeil
variable {K : Type} [Field K] [NumberField K] {k : Fld} [NumberField k]
theorem hasse (σ : k ≃+* K) (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0) (v : Pl K) (hv : Good W v) :
    |(a W v : ℝ)| ≤ 2 * √(q v) := by
  have ho : AutomorphicRepresentationsGL.Over σ.symm v (AutomorphicRepresentationsGL.plE σ v) := (AutomorphicRepresentationsGL.over_placeTransport σ v).symm
  obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k (AutomorphicRepresentationsGL.plE σ v)
  obtain ⟨hO, hq, h1, -⟩ := EllipticTateModule.br K ((algebraMap k Qb).comp (σ.symm : K →+* k)) k W v P
    (fun x => ⟨fun h => ⟨σ ⟨x, h⟩, by simp⟩, by rintro ⟨y, rfl⟩; exact (σ.symm y).2⟩) hΔ hP
    (EllipticTateModule.UnitaryHeckeCharacterCM.CMInductionSatakeRank.over_iff σ.symm ho e)
  have b := ((EllipticTateModule.L.goodReductionBasics₂ k _ hO).2 P _ hP (h1 hv)).2.2.1
  rw [hq] at b
  have b' : (a W v : ℝ) ^ 2 ≤ 4 * (q v : ℝ) := by exact_mod_cast b
  calc |(a W v : ℝ)| ≤ √(4 * (q v : ℝ)) := Real.abs_le_sqrt b'
    _ = 2 * √(q v) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
theorem key {A : AutomorphicTensorProduct.Isob k} (σ : k ≃+* K) (W : WeierstrassCurve K) [W.IsElliptic]
    (hG : ∀ P hP, Good (W.map (σ.symm : K →+* k)) (pl k P hP) →
      AutomorphicTensorProduct.SphI A (PolarisedDeformation.pt k P hP).v ∧ sI A P hP = sE (W.map (σ.symm : K →+* k)) (pl k P hP))
    (v : Pl K) (hv : Good W v) :
    AutomorphicTensorProduct.SphI A (AutomorphicRepresentationsGL.plE σ v) ∧ AutomorphicTensorProduct.satI A (AutomorphicRepresentationsGL.plE σ v) = sE W v ∧ SymplecticTransfer.qv (AutomorphicRepresentationsGL.plE σ v) = q v := by
  obtain ⟨g1, g2, g3⟩ := UnramifiedQuadraticLocalFactors.good_iff σ gm goodModelTransport_holds (AutomorphicRepresentationsGL.over_placeTransport σ v) W
  obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k (AutomorphicRepresentationsGL.plE σ v)
  have e' : pl k P hP = AutomorphicRepresentationsGL.plE σ v := HeightOneSpectrum.ext e
  obtain ⟨s, t⟩ := hG P hP (e' ▸ g1.2 hv)
  refine ⟨e' ▸ s, ?_, ?_⟩
  · have h : AutomorphicTensorProduct.satI A (pl k P hP) = sE (W.map (σ.symm : K →+* k)) (pl k P hP) := t
    rw [e'] at h
    rw [h]
    exact ModularityQuadraticParameters.sE_eq_of_q_eq_of_a_eq g3 (g2 hv)
  · show ((Ideal.absNorm (AutomorphicRepresentationsGL.plE σ v).asIdeal : ℕ) : ℝ) = _
    exact_mod_cast g3
theorem factor (W : WeierstrassCurve K) (v : Pl K) {s : Multiset ℂ} (hs : s = sE W v) (z : ℂ) :
    (s.map fun α => 1 - α * ((q v : ℝ) : ℂ) ^ (1 / 2 - z)).prod =
      1 - a W v * (q v : ℂ) ^ (-z) + (q v : ℂ) ^ (1 - 2 * z) := by
  obtain ⟨r, r', hr, hsum, hprod⟩ := ModularityStatementComparison.vieta ((a W v : ℂ) / (√(q v) : ℝ))
  have hs' : s = {r, r'} := by rw [hs, sE, hr]
  rw [hs']
  refine EllipticTateModule.UnitaryHeckeCharacterCM.CMInductionSatakeRank.euler (ModularityStatementComparison.q_pos v) hprod ?_ z
  rw [hsum]
  field_simp [ModularityQuadraticParameters.sqrt_ne (ModularityStatementComparison.q_pos v)]
end TotallyRealModularity.RealJInvariantHasseWeil
