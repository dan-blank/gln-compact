import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Statement
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.IdeleCharacterExtension
import Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
import Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.ProductFunctionOperator
open scoped NumberField Topology Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField Filter BaseChangeAndInduction.QuadraticCharacterInduction
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke ev afH plE completionTransportEquiv localIdeleEmbedding₂ cjI finiteAdeleNorm₂ nmI incl)
open LocalCoefficients.BaseChangeRankOne (IsUnramifiedLocalChar heckeCharCompNorm)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.IdeleCharacterExtension₃
section
variable {F L : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
theorem hecke_cjI_unif_eq_loc (χ : Hecke L) (σ : L ≃+* L) {v w : AdelicSymplecticBasics.Pl L} (h : v = plE σ w) (u : IsUnramifiedLocalChar (χ.loc w)) :
    χ.χ (cjI σ (localIdeleEmbedding₂ v (SymplecticTransfer.unif v))) = χ.loc w (SymplecticTransfer.unif w) := by
  subst h
  rw [NonSolubleDescent.SatakeConjugation.conjIdele_localEmbedding₂, ← χ.loc_apply, u.val (k := 1), zpow_one]
  rw [AutomorphicRepresentationsGL.Over.residue_card_eq_of_over (AutomorphicRepresentationsGL.over_placeTransport σ w), zpow_neg_one]
  exact (AutomorphicRepresentationsGL.norm_completionTransportEquiv w _).trans (SymplecticTransfer.norm_unif _)
end
variable {k k' k'' : Fld} [NumberField k] [NumberField k'] [NumberField k'']
theorem cv_eq_plE [IsCMField k] (w : AutomorphicTensorProduct.Pl k) : AutomorphicTensorProduct.cv w = plE (cc k) w := BaseChangeAndInduction.below_eq.2 rfl
theorem eventually_cofinite_und (h : k ≤ k') {p : AutomorphicTensorProduct.Pl k → Prop} (H : ∀ᶠ v in cofinite, p v) : ∀ᶠ w in cofinite, p (AutomorphicTensorProduct.und h w) :=
  (Set.Finite.biUnion H fun v _ => (BaseChangeAndInduction.ov h v).finite_toSet).subset fun w hw =>
    Set.mem_biUnion (x := AutomorphicTensorProduct.und h w) hw (BaseChangeAndInduction.mem_placesOver₆.2 rfl)
end TotallyRealModularity.IdeleCharacterExtension₃
