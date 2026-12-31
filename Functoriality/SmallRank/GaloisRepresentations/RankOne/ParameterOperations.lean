import Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Functoriality.SmallRank.PadicGroups.SquareIntegrable.Main
import Functoriality.SmallRank.PadicGroups.GenericRepresentations.JacquetModules
import Functoriality.SmallRank.PadicGroups.GenericRepresentations.CasselmanUnramified
import Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Topology WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A AutomorphicRepresentationsGL Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.Det
open AutomorphicRepresentationsGL.GaloisRepresentationBasics SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
variable {n : ℕ} {x : Pt} (S : SupercuspidalCorrespondenceExists)
include S
theorem locP : AutomorphicRepresentationsGL.LocalGLRepresentationTheorems :=
  have W := LocalCoefficients.wlf
  have ht := LocalCoefficients.ht S
  have z1 := LocalHarmonicAnalysis.zelevinskySegmentProducts_of_localLanglandsGL W ht
  have z97 := LocalHarmonicAnalysis.zelevinskyGenericUnlinked_of_localLanglandsGL W ht
  have z93 := LocalHarmonicAnalysis.zelevinskySquareIntegrable_of_genericUnlinked W ht z1 z97
  ⟨ht, LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds, z1, z93, z97, bernsteinZelevinsky_cuspidal_support, casselmanUnramifiedClassification_of_zelevinsky W ht z1 z97 bernsteinZelevinsky_cuspidal_support, gk W ht z1 z93 z97, adm⟩
theorem rec_iso {ρ ρ' : Rp (GLv (Fin n) x.v)} (h : ρ.Good) (e : IsIsomorphicRep ρ ρ') : rec' x _ ρ = rec' x _ ρ' :=
  ((LocalCoefficients.recs S).1 x).iso _ _ (Equiv.refl _) ρ ρ' h (e.imp fun e he g y => he g y)
theorem par_eq {π : Cusp x.k (Fin n)} {ρ} (h : π.IsLoc x.v ρ) : π.par x = rec' x _ ρ :=
  (rec_iso S h.1 ((LocalCoefficients.locF_holds _ n π x.v).2.2.1 ρ h)).symm
theorem parOps : T.ParOps := fun n x π => by
  obtain ⟨a1, -, -, a4, a5, -, a7, -⟩ := LocalCoefficients.locF_holds _ n π x.v
  have R := (LocalCoefficients.recs S).1 x
  have tw : ∀ t : ℝ, rec' x _ ((π.loc x.v).tw t) = SymmetricPowerDeduction.Loc.shift t (π.par x) := fun t =>
    ((recX LocalCoefficients.wlf (locP S) x).1 _ _ t a1.1).2.trans (tensor_normCharacter_eq_shift _ t)
  refine ⟨?_, fun χ => ?_, fun t => (par_eq S (a5 t)).trans (tw t), ?_, (R.dim _ _ a1.1).trans (Fintype.card_fin n),
    (locP S).cas x _ _ a1.1, fun y s σ π' e hσ c => ?_⟩
  · let ρ : Rp (GLv (Fin n) x.v) := ⟨(π.loc x.v).Y,
      { toFun := fun g => (π.loc x.v).π (SymplecticTransfer.starGL g)
        map_one' := by rw [show SymplecticTransfer.starGL (1 : GLv (Fin n) x.v) = 1 from Units.ext (by
          simp only [SymplecticTransfer.starGL, inv_one, Units.val_one, transpose_one]
          exact submatrix_one_equiv Fin.revPerm), map_one]
        map_mul' := fun g h => by
          rw [← map_mul]; congr 1; refine Units.ext ?_
          simp only [SymplecticTransfer.starGL, _root_.mul_inv_rev, Units.val_mul, transpose_mul]
          exact (submatrix_mul_equiv _ _ Fin.rev Fin.revPerm Fin.rev).symm }⟩
    have h := a7 ρ ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩
    rw [par_eq S h]
    exact R.dual _ _ _ a1.1 h.1 ((locP S).gk x n _ ρ a1.1 ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩)
  · rw [par_eq S (a4 χ)]
    exact R.tw _ _ _ a1.1 (((LocalCoefficients.habs _).2 χ).2 x.v).1
  · rw [← tw]; push_cast; rfl
  · obtain ⟨f, f1, f2, f3⟩ := LocalCoefficients.locConj _ _ σ n π π' x.v y.v c fun a => by
      rw [← x.ov, ← y.ov, e]; exact under_tr σ hσ a
    rw [par_eq S f3]
    exact (LocalCoefficients.recs S).2 x y s f e f1.continuous (fun a => ⟨σ a, hσ a, f2 a⟩)
      (fun b => ⟨σ.symm b, by rw [← hσ]; simp⟩) _ _ (LocalCoefficients.locF_holds _ n π' y.v).1.1
end LocalCoefficients.Det
