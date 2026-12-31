import ArtinConjecture.AllFields.EveryField.RankInduction.LocalError
import ArtinConjecture.AllFieldsProofs.RankInduction.RibbonInduction.Main
import ArtinConjecture.AllFieldsProofs.RankInduction.RibbonSuccessor.Algebra
import ArtinConjecture.AllFieldsProofs.RankInduction.RibbonInductionStep.ErrorVanishing
import ArtinConjecture.AllFieldsProofs.RankInduction.RibbonInductionStep.BlockFunctions
import ArtinConjecture.AllFieldsProofs.RankInduction.RibbonInductionStep.Regularity
import ArtinConjecture.AllFieldsProofs.RankInduction.NormalField.Main
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Levels.Homomorphisms
namespace ArtinAllFields.EF.RankInduction₂
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev} {a b m : ℕ} {𝔜 : Chain O A}
  {I : ℕ → ∀ n, ℕ → D.K.Lev → ℕ → Ideal (𝕋 O D.K n)} (H : LadderSegmentFamilies 𝔜 I)
  {V : ℕ → Ideal (𝔹 O D)} {𝔩 : Ideal (𝔹 O D)}

variable (𝔜 I 𝔩) in
structure Reached : Prop extends Uniserial 𝔩 where
  out : ∃ a, D.N ∣ a ∧ ∃ᶠ S in high A, ∃ 𝔭, Nice ((blk D 0).locus (𝔜.pt a (2 * D.b)) S) 𝔭 (𝔜.pt a _) ∧ Whole 0 𝔭 ∧
    𝔭.comap (blockMap O D _ 0) = 𝔩 ∧ InCodimOne ((blk D 0).locus (𝔜.pt a _) S) 𝔭 (Flat (I a _ 0 S))

include H
theorem LadderSegmentFamilies.into_succ (hV : IsLocal V 𝔩) (m0 : 0 < m) : Always A fun a n b S => Into (I a n b S) V (𝔜.pt a n) b S m →
    (∀ v g, ErrorRationalFunction (I a n b S) V (𝔜.pt a n) b S m v g 0 1) → Into (I a n b S) V (𝔜.pt a n) b S (m + 1) := by
  intro a n b h
  filter_upwards [H.family h, Filter.Eventually.filter_mono high_le (𝔜.base a n).eventually_isUnobstructed,
    Filter.Eventually.filter_mono high_le far_isLevel, H.rels_le (m + 1) h] with S hF hU hS homologyRelations hm hE
  exact ArtinAllFieldsProofs.RibbonSuccessorAlgebra.into_succ_at hV h.le (𝔜.base a n) hS.1 hU hF homologyRelations hm hE

end ArtinAllFields.EF.RankInduction₂
