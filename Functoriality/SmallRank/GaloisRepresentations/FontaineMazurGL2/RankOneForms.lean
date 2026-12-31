import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Statement
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
open NumberField Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.BaseChangeInfinitesimalCharacter
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp Hecke CP pz antiholomorphicExponents rhoB IsGaloisCharacterOfHecke)
open PolarisedDeformation (pt c1 UnramifiedWithFrobeniusCharpoly)
open AutomorphicTensorProduct (cf)
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

theorem card_inf [IsCMField K] {n : ℕ} (π : Cusp K (Fin n)) (τ : K →+* ℂ) : Multiset.card (π.inf τ) = n := by
  have hr : ¬ (InfinitePlace.mk τ).IsReal := InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _)
  simp only [Cusp.inf, dif_neg hr]
  split_ifs <;> simp only [pz, antiholomorphicExponents, Multiset.card_map] <;> exact BaseChangeAndInduction.Ar.card_complexParam LocalCoefficients.locInf π _

theorem frob_mu {ι : Ql l ≃+* ℂ} {χ : Hecke K} {μ : G → Ql l} (hc : IsGaloisCharacterOfHecke ι χ μ)
    {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (u : χ.Unr (AutomorphicRepresentationsGL.ptk K P hP).v) {φ : G} (hφ : IsFrob K P φ) :
    ι (μ φ⁻¹) = χ.loc (AutomorphicRepresentationsGL.ptk K P hP).v (SymplecticTransfer.unif _) := by
  obtain ⟨p1, p2⟩ := AutomorphicRepresentationsGL.frob_phi WeilDeligneTheory.weil inferInstance hP hφ
  have mi := hc.1.1
  have a := PolarisedDeformation.quotientKrullDim.reciprocityChar_eq_one_on_inertia hc hP hl u p2
  rw [mi _ hφ.1 _ p1] at a
  have b := mi _ (inv_mem hφ.1) _ hφ.1
  rw [inv_mul_cancel, hc.1.2.1] at b
  have q1 : μ φ⁻¹ = μ (WeilDeligneTheory.Phi K P) :=
    calc μ φ⁻¹ = μ φ⁻¹ * (μ φ * μ (WeilDeligneTheory.Phi K P)) := by rw [a, mul_one]
      _ = _ := by rw [← mul_assoc, ← b, one_mul]
  rw [q1]
  exact PolarisedDeformation.quotientKrullDim.rc_phi hc hP hl u

end TotallyRealModularity.BaseChangeInfinitesimalCharacter
