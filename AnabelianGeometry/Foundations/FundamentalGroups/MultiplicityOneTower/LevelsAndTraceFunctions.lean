import Mathlib
import AnabelianGeometry.Foundations.Combinatorics.BackAndForth.GradedEquivalence
import AnabelianGeometry.Foundations.Assembly.FiniteClasses.Family
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Representations

noncomputable section
open Pointwise
namespace PadicSections
namespace G
namespace MultiplicityOne₂
open B
variable {l : ℕ} [Fact l.Prime] {I : Type} {C : I → Cv l} {n : ℕ} {Qm : Type} [Group Qm]

structure FramedCuspidalLevel (C : I → Cv l) (n : ℕ) (Qm : Type) [Group Qm] (G : Type) [Group G] [TopologicalSpace G] where
  E : Type
  [gE : Group E] [tE : TopologicalSpace E] [tgE : IsTopologicalGroup E] [cE : CompactSpace E] [hE : T2Space E]
  [dE : TotallyDisconnectedSpace E]
  π : E →* G
  cont : Continuous π
  onto : Function.Surjective π
  c : Fin n → π.ker
  nu : π.ker →* Qm
  keeps : GenusZeroNumberField.Keeps π c
  inn : ∀ e : E, ∃ q : Qm, ∀ x, nu (MulAut.conjNormal e x) = q * nu x * q⁻¹
  pl : ∀ e : E, ∃ a : ℕ, ∀ x : π.ker, x⁻¹ * MulAut.conjNormal (e ^ l ^ a) x ∈ FrattiniFrame.frattiniSeries₂ π.ker l 1
  dense : Dense {g | ∃ i S lab Q al ph e, π e = g ∧ FrobeniusMarkingWitness π c (C i) S lab Q al ph e}
attribute [instance] FramedCuspidalLevel.gE FramedCuspidalLevel.tE FramedCuspidalLevel.tgE FramedCuspidalLevel.cE FramedCuspidalLevel.hE FramedCuspidalLevel.dE

variable {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']

def IsNextLevel (V : FramedCuspidalLevel C n Qm G) (V₁ : FramedCuspidalLevel C (n + 1) Qm V.E) : Prop :=
  ∀ i S lab Q al ph e, FrobeniusMarkingWitness V.π V.c (C i) S lab Q al ph e → ∀ y, y ∉ S →
    (∃ W, CurveTraceFormula.lies W y ∧ CurveTraceFormula.keeps ph 1 W) → ∀ S₁, S₁ = insert y S →
    ∃ al₁ ph₁ e₁, FrobeniusMarkingWitness V₁.π V₁.c (C i) S₁ (Fin.snoc lab y) Q al₁ ph₁ e₁ ∧ V₁.π e₁ = e ∧
      (∀ σ₁ σ, FrattiniFrame.IsRes l σ₁ σ → V₁.nu (al₁ σ₁) = V.nu (al σ)) ∧
      ∀ a b : (C i).L, ph (algebraMap _ _ a) = algebraMap _ _ b → ph₁ (algebraMap _ _ a) = algebraMap _ _ b

def IsTracePair (V : FramedCuspidalLevel C n Qm G) (V' : FramedCuspidalLevel C n Qm G') (H : Subgroup G) (H' : Subgroup G') (f : G → ℤ_[l]) (f' : G' → ℤ_[l]) : Prop :=
  f ∈ TT l H ∧ f' ∈ TT l H' ∧ ∀ i S lab Q al al' ph e e', FrobeniusMarkingWitness V.π V.c (C i) S lab Q al ph e →
    FrobeniusMarkingWitness V'.π V'.c (C i) S lab Q al' ph e' → (∃ q : Qm, ∀ σ, V'.nu (al' σ) = q * V.nu (al σ) * q⁻¹) → f (V.π e) = f' (V'.π e')

def Sim (V : FramedCuspidalLevel C n Qm G) (V' : FramedCuspidalLevel C n Qm G') (H : Subgroup G) (H' : Subgroup G') (g : G) (g' : G') : Prop :=
  ∀ f f', IsTracePair V V' H H' f f' → f g = f' g'

end MultiplicityOne₂
open MultiplicityOne₂

end G
end PadicSections
