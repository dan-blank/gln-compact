import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.Defs
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SmoothPoints
import Functoriality.SmallRank.GaloisRepresentations.LiftingRings.TypeEquationsFromCongruences
import Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.CrystallineTensorProducts
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.HarrisTrick
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryEveryRank.Defs
import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.HarrisTrickStatement
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.UnitaryHeckeCharacter
import Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Crystallinity
import Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
import Functoriality.SmallRank.GaloisRepresentations.LiftingTheorems.TowerPrescribedCompletion
import Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.BlockStructures
import Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Conjugates
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.UnipotentTensorKernel
import Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesQuotients
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.X
namespace MonodromyLiftingTowers
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open PolarisedDeformation.mh1
variable {l n : ℕ} [Fact l.Prime]

theorem spread {K : Fld} [NumberField K] {f : ℤ} {h : HodgeTateWeightFamily l} (w : IsConjugateSymmetricWeights K f h) :
    ∃ s : ℕ, Odd s ∧ ¬ l ∣ s ∧ ∀ τ, ∀ x ∈ h τ, ∀ y ∈ h τ, x - y < s := by
  have lp : l.Prime := Fact.out
  let rs : (Qb →+* Ql l) → (K →+* Ql l) := fun τ => τ.comp (algebraMap K Qb)
  have key : ∀ τ τ', rs τ = rs τ' → h τ = h τ' := fun τ τ' e => by
    obtain ⟨g, eg⟩ := PolarisedDeformation.th2.emb_conj τ τ'
    have gK : g ∈ Gal K := mem_Gal.2 fun x hx => τ.injective (by
      rw [eg]
      exact (RingHom.congr_fun e ⟨x, hx⟩).symm)
    rw [← (w τ).1 g gK]
    exact congrArg h (RingHom.ext eg)
  let F : (K →+* Ql l) → ℕ := fun φ => if z : ∃ τ, rs τ = φ then ((h z.choose).map Int.natAbs).sum else 0
  have b : ∀ τ, ∀ x ∈ h τ, x.natAbs ≤ ∑ φ, F φ := fun τ x hx => by
    have z : ∃ τ', rs τ' = rs τ := ⟨τ, rfl⟩
    refine le_trans ?_ (Finset.single_le_sum (f := F) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (rs τ)))
    simp only [F, dif_pos z]
    rw [key _ _ z.choose_spec]
    exact Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem _ hx)
  generalize ∑ φ, F φ = t at b
  refine ⟨2 * (l * t) + 1, odd_two_mul_add_one _, fun d => lp.one_lt.ne' (Nat.dvd_one.1
    ((Nat.dvd_add_right (Dvd.dvd.mul_left (Dvd.intro _ rfl) 2)).1 d)), fun τ x hx y hy => ?_⟩
  have h1 := b τ x hx
  have h2 := b τ y hy
  have h3 : t ≤ l * t := Nat.le_mul_of_pos_left _ lp.pos
  omega

end MonodromyLiftingTowers
end AutomorphyLifting.X
end
end
