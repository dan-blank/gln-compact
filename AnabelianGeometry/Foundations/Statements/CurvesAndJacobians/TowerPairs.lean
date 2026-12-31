import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian
import AnabelianGeometry.Foundations.Statements.NonIsotrivialCurves.Defs

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

structure T2 (K k : Type) [Field K] [Field k] [Algebra K k] where
  T : Type
  T' : Type
  [fT : Field T]
  [fT' : Field T']
  [iT : Algebra k T]
  [iT' : Algebra k T']
  Pg : Type
  [gP : Group Pg]
  d : Pg →* (k ≃ₐ[K] k)
  ρ : Pg →* RingAut T
  ρ' : Pg →* RingAut T'

attribute [instance] T2.fT T2.fT' T2.iT T2.iT' T2.gP

section S

variable {K k X G : Type} [Field K] [Field k] [Algebra K k] [Field X] [Algebra k X] [Group G]

def Fxd (ρ : G →* RingAut X) (N : Subgroup G) : Set X := {x | ∀ g ∈ N, ρ g x = x}

variable (k) in
def fx (ρ : G →* RingAut X) (N : Subgroup G) : IntermediateField k X :=
  IntermediateField.adjoin k (Fxd ρ N)

end S

section P

variable {k F E G : Type} [Field k] [Field F] [Field E] [Field G] [Algebra k F] [Algebra k E] [Algebra k G]

def kaA (γ : E ≃ₐ[k] E) : B.ConstantPreservingAut₃ k E :=
  ⟨γ.toRingEquiv, fun c => ⟨c, γ.commutes c⟩, fun c => ⟨c, γ.symm.commutes c⟩⟩

def pu (a : F →ₐ[k] E) : B.Pic k F →+ B.Pic k E :=
  if h : ∃ u : B.Pic k F →+ B.Pic k E, ∀ (D : B.HDiv k F) (D' : B.HDiv k E), ZarhinThetaJacobians.IsDivisorPullback₂ a D D' →
      u (QuotientAddGroup.mk D) = QuotientAddGroup.mk D' then Classical.choose h else 0

def ph (a : F →ₐ[k] E) : B.Pic k E →+ B.Pic k F :=
  if h : ∃ u : B.Pic k E →+ B.Pic k F, ∀ (D' : B.HDiv k E) (D : B.HDiv k F), ZarhinThetaJacobians.IsDivisorPushforward a D' D →
      u (QuotientAddGroup.mk D') = QuotientAddGroup.mk D then Classical.choose h else 0

end P

section K

variable {K k X G : Type} [Field K] [Field k] [Algebra K k] [Field X] [Algebra k X] [Group G]

def IsKummerClass₂ (l : ℕ) (ρ : G →* RingAut X) (N : Subgroup G) (χ : N →* kˣ) (x : B.Pic k (fx k ρ N)) : Prop :=
  ∃ (n : ℕ) (y : X) (f : fx k ρ N) (D : B.HDiv k (fx k ρ N)), y ^ l ^ n = (f : X) ∧ f ≠ 0 ∧
    B.IsDivOf k (fx k ρ N) f (l ^ n • D) ∧ x = QuotientAddGroup.mk D ∧
    ∀ g : N, ρ g y = ((χ g : kˣ) : k) • y

end K

end PadicSections.G.Mv
