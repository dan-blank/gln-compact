import ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.WeightCharacter
import ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.QuotientConditions
import ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.OrderDivides
import ArtinConjecture.AllFields.EveryField.PatchedComplexes.Twist.InducedModules
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.Zeta ArtinAllFieldsProofs.StepFrameModP
variable {p n M q r : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {S : Set (Pl K)} (δ : Fin n → (Af K)ˣ →* Rˣ)

variable (S) in
def wT (𝔟 : Ideal R) (θ : (Af K)ˣ →* Rˣ) (x : GA K n) : (R ⧸ 𝔟)ˣ :=
  wB X 𝔫 S δ 𝔟 x * (Units.map (Ideal.Quotient.mk 𝔟).toMonoidHom (θ (X.cls (part S x))))⁻¹

theorem twistedWeight_part_compl (𝔟 : Ideal R) (θ : (Af K)ˣ →* Rˣ) (a : GA K n) : wT X 𝔫 S δ 𝔟 θ (part Sᶜ a) = 1 := by
  have h : part S (part Sᶜ a) = 1 := by rw [part_part, Set.inter_compl_self]; exact ArtinAllFields.Cx.Lc.part_empty _
  rw [wT, wB_part_compl, h, map_one, map_one, map_one, inv_one, mul_one]

variable [NeZero q]

end ArtinAllFieldsProofs.StageKoszulMapReduction
