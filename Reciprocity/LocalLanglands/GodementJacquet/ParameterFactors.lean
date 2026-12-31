import Reciprocity.LocalLanglands.GodementJacquet.Propositions
import Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Functoriality.SmallRank.LFunctions.LocalRankinSelberg.GammaMultiplicativity
import Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem

open NumberField Filter Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace LocalLanglandsTheory
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob)

theorem twist_eq_self_of_eq_one {H : Type} [Group H] (ρ : Rp H) {c : H →* ℂˣ} (h : ∀ g, c g = 1) : twC ρ c = ρ := by
  obtain ⟨Y, π⟩ := ρ
  unfold twC
  congr 1
  ext g y
  simp [h]

theorem generic_triv (model : J_model) {x : Pt} {ψ} (psi : GoodPsi x ψ) : Generic (triv (GLv (Fin 1) x.v)) ψ := by
  have inv : GoodPsi x ψ⁻¹ := ⟨psi.1.comp continuous_neg, fun h => psi.2 (inv_eq_one.1 h)⟩
  have := (model x 1 (triv _) ψ⁻¹ one_pos AutomorphicRepresentationsGL.Lc.good_triv inv).2.1 (fun _ => 1)
  rw [inv_inv] at this
  exact ⟨_, this.2 ⟨1, rfl⟩, fun h => one_ne_zero (congrFun h 1)⟩

theorem rec_of (model : J_model) (gj : GodementJacquet) (recs : IsRecs rec') : GodementJacquetRec := fun x n ρ ψ pos good psi generic => by
  have R := recs.1 x
  have e : tenP (rec' x _ ρ) (rec' x _ (triv (GLv (Fin 1) x.v))) = rec' x _ ρ := by
    have a := R.gl1 1 continuous_const
    have b := R.tw _ ρ 1 good continuous_const
    rw [twist_eq_self_of_eq_one _ fun _ => rfl] at a b
    rw [a, ← b]
  obtain ⟨P, Pd, ε, h⟩ := LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds x n 1 ρ (triv _) ψ pos one_pos good AutomorphicRepresentationsGL.Lc.good_triv psi generic (generic_triv model psi)
  refine ⟨⟨P, Pd, ε, (gj x n ρ ψ pos good psi generic P Pd ε).2 h⟩, fun P Pd ε k s => ?_⟩
  have := R.pair n 1 ρ (triv _) ψ P Pd ε pos one_pos good AutomorphicRepresentationsGL.Lc.good_triv psi generic (generic_triv model psi)
    ((gj x n ρ ψ pos good psi generic P Pd ε).1 k) s
  rwa [e] at this

end LocalLanglandsTheory
