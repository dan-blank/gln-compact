import AnabelianGeometry.Foundations.Statements.DigitWordLemma.Defs
import AnabelianGeometry.Foundations.Combinatorics.DigitWords.Statements

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

section
variable {W : Type} [CommRing W] {pW : W} {Sg : Type}

def wordCharacterProduct {G : Type} (ch : G → Sg → Wˣ) (g : G) (w : List Sg) : Wˣ := (w.map (ch g)).prod

def Sym (q : ℕ) (Mt : Model W pW Sg) (G : Type) [Group G]
    (ac : ∀ κ, G →* (Mt.A κ ≃ₗ[PowerQuotientRing W pW κ] Mt.A κ)) (ch : G → Sg → Wˣ) : Prop :=
  (∀ κ g x, Mt.ps κ (ac (κ + 1) g x) = ac κ g (Mt.ps κ x)) ∧ (∀ g d, ch g d ^ (q - 1) = 1) ∧
  ∀ κ g d x, ac κ g (Mt.T d κ x) =
    (Ideal.Quotient.mk (Ideal.span {pW ^ κ}) (ch g d : W)) • Mt.T d κ (ac κ g x)

end

end Hzk
end G
end PadicSections
