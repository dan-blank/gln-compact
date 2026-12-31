import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.JointEndomorphismFamilies
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.FiniteMonoidFamilies

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel IdempotentCornerMaps

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}
variable (Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)) (Mv : Model W0 (p : W0) (SiV X))
  (G PP : Type)

def JointLevelMonoid (κ : ℕ) : Type :=
  (Md.L κ →ₗ[Wkk X om κ] Md.L κ) × (Mu.L κ →ₗ[Wkk X om κ] Mu.L κ) × (Mt.L κ →ₗ[Wkk X om κ] Mt.L κ) ×
  (Fin X.J → (Mv.L κ →ₗ[PowerQuotientRing W0 (p : W0) κ] Mv.L κ)) × (G → rootsOfUnity (qq X - 1) (WittRingOfSource X om)) ×
  (PP → rootsOfUnity (qq X - 1) (WittRingOfSource X om))

instance JointLevelMonoid_monoid (κ : ℕ) : Monoid (JointLevelMonoid Md Mu Mt Mv G PP κ) := by
  unfold JointLevelMonoid; infer_instance

instance JointLevelMonoid_top (κ : ℕ) : TopologicalSpace (JointLevelMonoid Md Mu Mt Mv G PP κ) := ⊥

instance JointLevelMonoid_disc (κ : ℕ) : DiscreteTopology (JointLevelMonoid Md Mu Mt Mv G PP κ) := ⟨rfl⟩

variable {Md Mu Mt Mv G PP}

variable (hd : Md.IsNonemptyWordModel) (hu : Mu.IsNonemptyWordModel) (ht : Mt.IsNonemptyWordModel) (hv : Mv.IsNonemptyWordModel)
  (ch : G → LetterTuple X → (WittRingOfSource X om)ˣ) (la : PP → LetterTuple X → (WittRingOfSource X om)ˣ)
  (hch : ∀ g d, ch g d ^ (qq X - 1) = 1) (hla : ∀ P d, la P d ^ (qq X - 1) = 1)

end

end Hzk
end G
end PadicSections
