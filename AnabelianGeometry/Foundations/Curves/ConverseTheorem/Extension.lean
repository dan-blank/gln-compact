import Mathlib
import AnabelianGeometry.Foundations.Curves.ConverseTheorem.Equivariance

noncomputable section

namespace PadicSections
namespace G

open B HR ConstantCurveSections RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap Polynomial

namespace CapConvB

open CapConvA

variable {K : Type} [Field K] {p : ℕ} {L A : Type} [Field L] [Field A] [Algebra (kF (K := K) p) L]
  [Algebra L A] {L0 : Type} [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A]
  {T : IntermediateField L A}

def pe (pi : L →+* HE.Cl K) [Algebra.IsAlgebraic L T] : T →+* HE.Cl K :=
  letI := pi.toAlgebra
  (IsAlgClosed.lift : T →ₐ[L] HE.Cl K).toRingHom

theorem pe_algebraMap (pi : L →+* HE.Cl K) [Algebra.IsAlgebraic L T] (y : L) :
    pe pi (algebraMap L T y) = pi y := by
  letI := pi.toAlgebra
  exact (IsAlgClosed.lift : T →ₐ[L] HE.Cl K).commutes y

theorem exists_galoisToTowerHom [Fact p.Prime] [CharP (HE.Cl K) p] (pi : L →+* HE.Cl K) [Algebra.IsAlgebraic L T]
    [Normal L T]
    (hgen : Subfield.closure (Set.range (algebraMap (kF (K := K) p) L) ∪ Set.range (algebraMap L0 L)) = ⊤)
    (ha : ∀ (e : TowerAutomorphismGroup L0 T) (g : HE.GK K), LiftsOnConstants (K := K) (p := p) e g → ∀ y y' : L,
      e (algebraMap L T y) = algebraMap L T y' → pi y' = g (pi y))
    (hlift : ∀ g : HE.GK K, ∃ e : TowerAutomorphismGroup L0 T, LiftsOnConstants (K := K) (p := p) e g) (g : HE.GK K) :
    ∃ ω : TowerAutomorphismGroup L0 T, ∀ t, pe pi (ω t) = g (pe pi t) := by
  obtain ⟨e, he⟩ := hlift g
  letI := pi.toAlgebra
  let P : T →ₐ[L] HE.Cl K := IsAlgClosed.lift
  have hP : ∀ t, pe pi t = P t := fun _ => rfl
  let ψ : T →ₐ[L] HE.Cl K :=
    { toRingHom := (g : HE.Cl K →+* HE.Cl K).comp (P.toRingHom.comp (e.symm : T →+* T))
      commutes' := by
        intro y
        obtain ⟨y'', hy''⟩ := aut_preserves_functionField (K := K) (p := p) (L0 := L0) (T := T) hgen e.symm y
        have h1 : e (algebraMap L T y'') = algebraMap L T y := by
          rw [← hy'']; exact e.apply_symm_apply _
        have h2 := ha e g he y'' y h1
        show g (P (e.symm (algebraMap L T y))) = pi y
        rw [hy'', P.commutes]
        exact h2.symm }
  letI : Algebra T (HE.Cl K) := P.toRingHom.toAlgebra
  haveI : IsScalarTower L T (HE.Cl K) := IsScalarTower.of_algebraMap_eq (fun y => (P.commutes y).symm)
  let h : T ≃ₐ[L] T := ψ.restrictNormal' T
  have hh : ∀ t, P (h t) = ψ t := fun t => AlgHom.restrictNormal_commutes ψ T t
  refine ⟨(h.restrictScalars L0) * e, fun t => ?_⟩
  show pe pi (h (e t)) = _
  rw [hP, hh]
  show g (P (e.symm (e t))) = _
  rw [e.symm_apply_apply]
  rfl

section Om

variable [Fact p.Prime] [CharP (HE.Cl K) p] (pi : L →+* HE.Cl K) [Normal L T]
    (hgen : Subfield.closure (Set.range (algebraMap (kF (K := K) p) L) ∪ Set.range (algebraMap L0 L)) = ⊤)
    (ha : ∀ (e : TowerAutomorphismGroup L0 T) (g : HE.GK K), LiftsOnConstants (K := K) (p := p) e g → ∀ y y' : L,
      e (algebraMap L T y) = algebraMap L T y' → pi y' = g (pi y))
    (hlift : ∀ g : HE.GK K, ∃ e : TowerAutomorphismGroup L0 T, LiftsOnConstants (K := K) (p := p) e g)

theorem eq_of_pe_apply_eq {ω ω' : TowerAutomorphismGroup L0 T} {g : HE.GK K} (h : ∀ t, pe pi (ω t) = g (pe pi t))
    (h' : ∀ t, pe pi (ω' t) = g (pe pi t)) : ω = ω' := by
  exact AlgEquiv.ext fun t => (pe pi).injective ((h t).trans (h' t).symm)

def om : HE.GK K →* TowerAutomorphismGroup L0 T where
  toFun g := Classical.choose (exists_galoisToTowerHom pi hgen ha hlift g)
  map_one' := eq_of_pe_apply_eq pi (Classical.choose_spec (exists_galoisToTowerHom pi hgen ha hlift 1))
    (fun t => by simp)
  map_mul' g g' := eq_of_pe_apply_eq pi (Classical.choose_spec (exists_galoisToTowerHom pi hgen ha hlift (g * g')))
    (fun t => by
      show pe pi (Classical.choose (exists_galoisToTowerHom pi hgen ha hlift g)
        (Classical.choose (exists_galoisToTowerHom pi hgen ha hlift g') t)) = _
      rw [Classical.choose_spec (exists_galoisToTowerHom pi hgen ha hlift g),
        Classical.choose_spec (exists_galoisToTowerHom pi hgen ha hlift g')]
      rfl)

end Om

end CapConvB

end G
end PadicSections
