import AnabelianGeometry.Foundations.Curves.PicardFrobenius.GenerationStatement

noncomputable section

namespace PadicSections
namespace G

open HE

def PicardActionIterate : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (s : B.ConstantPreservingAut₃ k F) (M : ℕ) (D : B.PicardZero k F),
    (B.PicardZero.push B.placeDegreeAutInvariant_holds.{0} s)^[M] D =
      B.PicardZero.push B.placeDegreeAutInvariant_holds.{0} (PadicSections.O.ConstantPreservingAutPowers.pow s M) D

end G
end PadicSections

end
