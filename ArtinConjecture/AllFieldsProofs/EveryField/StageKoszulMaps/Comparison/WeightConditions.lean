import ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.WeightCharacter
import ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.QuotientConditions
import ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.OrderDivides
import ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.EndSplitting
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.Zeta
variable {p n M q r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] [NeZero q]
variable (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B)

theorem split_basic {R : Type} [CommRing R] [Algebra ℤ_[p] R] [IsSt p R] (pos : n ≠ 0) {S : Set (Pl K)} {δ : Fin (n + 1) → (Af K)ˣ →* Rˣ}
    (h : IsChar p S δ) {V : Rep.{0} R (GroupTimesTorus n M K)} (hV : 𝔫.IsBasic S V) : ArtinAllFields.CyclicPatchedModules.IsSplit (chainBoundarySequence X S B δ V).incl (chainBoundarySequence X S B δ V).proj :=
  isSplit_of_hasBlockLattices X B pos (𝔫.wild.trans h.lev.wild) h (IsBasic.hasBlockLattices_of_isBasic 𝔫 hV) (IsBasic.free 𝔫 h.lev.finite hV)

end ArtinAllFieldsProofs.StageKoszulMapReduction
