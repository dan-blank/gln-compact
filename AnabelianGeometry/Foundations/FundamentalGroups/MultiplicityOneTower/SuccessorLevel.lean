import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.Statements
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.LevelsAndTraceFunctions
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.KernelLemmas

noncomputable section
open Pointwise
namespace PadicSections
namespace G
namespace NextLevelData
open B FrattiniFrame MultiplicityOne₂

structure In {l n : ℕ} [Fact l.Prime] {I : Type} {C : I → Cv l} {Qm G : Type} [Group Qm] [Group G]
    [TopologicalSpace G] (V : FramedCuspidalLevel C n Qm G) (X : VirtualCurveGroupData l) (e0 : X.DD) where
  ι : X.E ≃ₜ* V.E
  hn : X.n = n
  hF : ∀ z, z ∈ X.F ↔ ι z ∈ V.π.ker
  hD : ∀ i S lab Q al ph e, FrobeniusMarkingWitness V.π V.c (C i) S lab Q al ph e → ∀ y, y ∉ S →
      (∃ W, CurveTraceFormula.lies W y ∧ CurveTraceFormula.keeps ph 1 W) → ∃ d eb, ι (X.dE d) = e ∧ HasFullDatumAt (C i) S lab Q ph y (X.full d) eb ∧
        ∀ g, ι (X.mark d g : X.E) = (al (eb g) : V.E)
  E' : Type
  [gE : Group E']
  [tE : TopologicalSpace E']
  [tgE : IsTopologicalGroup E']
  [cE : CompactSpace E']
  [dE : TotallyDisconnectedSpace E']
  π' : E' →* X.E
  π'' : E' →* X.E
  iF : (X.full e0).D.E ≃ₜ* π'.ker
  pc : Continuous π'
  ps : Function.Surjective π'
  h7 : ∀ (y : E') (x y' : (X.full e0).D.E), ((iF y' : π'.ker) : E') = y * (iF x : E') * y⁻¹ →
      ((X.mark e0 (sdPi _ y') : X.F) : X.E) = π'' y * (X.mark e0 (sdPi _ x) : X.E) * (π'' y)⁻¹
  h8 : ∀ (y : E') (o : Option (Fin (X.full e0).D.r)), ∃ f : (X.full e0).D.E,
      ∀ x ∈ generatorClosedSubgroup (X.full e0).D o, ∃ x' ∈ generatorClosedSubgroup (X.full e0).D o,
        y * (iF x : E') * y⁻¹ = (iF (f * x' * f⁻¹) : E')
  h9 : ∀ d : X.DD, ∃ alp : (X.full d).D.E ≃ₜ* (X.full e0).D.E, vcOver X e0 d alp ∧
      (generatorClosedSubgroup (X.full d).D none).map alp.toMulEquiv.toMonoidHom = generatorClosedSubgroup (X.full e0).D none ∧
      ∃ e' : E', π' e' = X.dE d ∧ π'' e' = X.dE d ∧ ∀ x : (X.full e0).D.E,
        (iF (alp ((X.full d).rho 1 1 (alp.symm x))) : E') = e' * (iF x : E') * e'⁻¹

attribute [instance] In.gE In.tE In.tgE In.cE In.dE

variable {l n : ℕ} [Fact l.Prime] {I : Type} {C : I → Cv l} {Qm G : Type} [Group Qm] [Group G]
  [TopologicalSpace G] {V : FramedCuspidalLevel C n Qm G} {X : VirtualCurveGroupData l} {e0 : X.DD}

namespace In
variable (J : In V X e0)

instance t2 : T2Space J.E' := KernelFrattiniClosed.t2

def π₁ : J.E' →* V.E := J.ι.toMulEquiv.toMonoidHom.comp J.π'

theorem π₁_apply (y : J.E') : J.π₁ y = J.ι (J.π' y) := rfl

theorem kE : J.π₁.ker = J.π'.ker := MonoidHom.ker_comp_of_injective _ _ J.ι.injective

def groupEquivNextLevelKernel : (X.full e0).D.E ≃ₜ* J.π₁.ker := J.iF.trans (KernelFrattiniClosed.kc J.kE.symm)

theorem coe_kernel_equiv_apply (x : (X.full e0).D.E) : ((J.groupEquivNextLevelKernel x : J.π₁.ker) : J.E') = (J.iF x : J.E') := rfl

def c₁ : Fin (n + 1) → J.π₁.ker :=
  Fin.snoc (α := fun _ => J.π₁.ker)
    (fun i => J.groupEquivNextLevelKernel ((X.full e0).D.c (Fin.cast ((X.hr e0).trans J.hn).symm i))) (J.groupEquivNextLevelKernel (X.full e0).D.de)

def ιF : X.F →* V.π.ker where
  toFun z := ⟨J.ι z, (J.hF z).1 z.2⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp

theorem ιF_val (z : X.F) : ((J.ιF z : V.π.ker) : V.E) = J.ι z := rfl

def nu₁ : J.π₁.ker →* Qm :=
  V.nu.comp (J.ιF.comp ((X.mark e0).toMulEquiv.toMonoidHom.comp
    ((QuotientGroup.mk' (sdJ (X.full e0).D)).comp J.groupEquivNextLevelKernel.symm.toMulEquiv.toMonoidHom)))

theorem nu₁_apply (x : J.π₁.ker) :
    J.nu₁ x = V.nu (J.ιF (X.mark e0 (sdPi _ (J.groupEquivNextLevelKernel.symm x)))) := rfl

end In

namespace In
variable (J : In V X e0)

theorem closure_zpowers_eq_map_generatorClosedSubgroup (o : Option (Fin (X.full e0).D.r)) :
    (Subgroup.zpowers (J.groupEquivNextLevelKernel (sdGen (X.full e0).D o))).topologicalClosure =
      (generatorClosedSubgroup (X.full e0).D o).map J.groupEquivNextLevelKernel.toMulEquiv.toMonoidHom := by
  rw [generatorClosedSubgroup, KernelFrattiniClosed.closure_map, MonoidHom.map_zpowers]
  rfl

end In
end NextLevelData
end G
end PadicSections
