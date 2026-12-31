import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma
import AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces
import AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.CodimensionOne
import AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.DimensionDrop

noncomputable section

namespace PadicSections
namespace V

open B

def GenusExists : Prop :=
  ∀ (E FE : Type) [Field E] [Field FE] [Algebra E FE], IsFunField E FE →
    ∃ g : ℕ, IsGenus E FE (g : ℤ)

section

variable {E FE : Type} [Field E] [Field FE] [Algebra E FE]

theorem LocCh_le_succ {g : ℤ} (hg : IsGenus E FE g) (D : HDiv E FE) (Q : HPlace E FE)
    (hQ : Q.deg = 1) :
    Module.finrank E (LSp (D + Finsupp.single Q 1)) ≤ Module.finrank E (LSp D) + 1 := by
  have hfin := (hg.1 (D + Finsupp.single Q 1)).1
  have hfD := (hg.1 D).1
  rw [riemannRochSpace_eq_riemannRochSubspace₂] at hfin hfD ⊢
  rw [riemannRochSpace_eq_riemannRochSubspace₂]
  have h := PadicSections.K.RiemannRochCodimOne.codim1 Q hQ (D + Finsupp.single Q 1) _ hfin le_rfl
  rw [add_sub_cancel_right] at h
  have := Submodule.finrank_mono (inf_le_right :
    (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ (D + Finsupp.single Q 1) ⊓ PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ D) ≤ PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ D)
  omega

end

end V
end PadicSections
