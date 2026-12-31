import ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.TwistedModuleInduced
import ArtinConjecture.AllFieldsProofs.EveryField.StageFrame.ChainTwist
import ArtinConjecture.AllFieldsProofs.EveryField.StageFrame.TwistedQuotient
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.Zeta ArtinAllFields.Zeta.FrameConstruction ArtinAllFieldsProofs.FineGroupModule ArtinAllFieldsProofs.StepFrameModP
variable {p n M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {S : Set (Pl K)}

theorem twisted_module_eq_piZero (𝔟 : Ideal R) {F : Type} [AddCommGroup F] [Module (R ⧸ 𝔟) F] (δ : Fin n → (Af K)ˣ →* Rˣ) (θ : (Af K)ˣ →* Rˣ)
    (hθ : IsLocallyConstant θ) (nil : IsNilpotent (p : R)) (sm : ∀ i, IsLocallyConstant (δ i ∘ part S)) :
    piTw X S S ((Units.map (Ideal.Quotient.mk 𝔟 : R →* R ⧸ 𝔟)).comp θ) (piZero X 𝔫 S (R ⧸ 𝔟) F (wB X 𝔫 S δ 𝔟)) =
      piZero X 𝔫 S (R ⧸ 𝔟) F (wT X 𝔫 S δ 𝔟 θ) := by
  have hθ₂ : IsLocallyConstant ((Units.map (Ideal.Quotient.mk 𝔟 : R →* R ⧸ 𝔟)).comp θ) := by
    rw [MonoidHom.coe_comp]; exact hθ.comp _
  show ArtinAllFields.EF.Op.DualOperator.tsub X S _ (pi p S S _) = _
  rw [pi_piZero_self X 𝔫 (exists_nhds_wB_eq_one X 𝔫 δ 𝔟 nil sm), tsub_piZero X 𝔫 _ hθ₂]
  rfl


end ArtinAllFieldsProofs.StageKoszulMapReduction
