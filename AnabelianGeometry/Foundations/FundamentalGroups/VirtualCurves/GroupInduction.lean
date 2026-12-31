import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Pushforward

noncomputable section

namespace PadicSections
namespace G

variable {l : ℕ}

def closedCyclicSubgroup {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {n : ℕ}
    (c : Fin n → E) (i : Fin n) : Subgroup E :=
  (Subgroup.zpowers (c i)).topologicalClosure

def vcChar {E : Type} [Group E] {m : ℕ} (N : Subgroup E) (χ : E → ZMod m) : Prop :=
  ∀ x ∈ N, ∀ y ∈ N, χ (x * y) = χ x + χ y

structure VirtualCurveGroupData (l : ℕ) where
  E : Type
  [gE : Group E] [tE : TopologicalSpace E] [tgE : IsTopologicalGroup E]
  [cE : CompactSpace E] [dE' : TotallyDisconnectedSpace E]
  F : Subgroup E
  [nF : F.Normal]
  clF : IsClosed (F : Set E)
  n : ℕ
  c : Fin n → E
  cF : ∀ i, c i ∈ F
  keeps : ∀ (e : E) (i : Fin n), ∃ f ∈ F,
    (closedCyclicSubgroup c i).map (MulAut.conj e).toMonoidHom = (closedCyclicSubgroup c i).map (MulAut.conj f).toMonoidHom
  DD : Type
  dE : DD → E
  dQ : DD → ℕ
  Qge : ∀ d, 2 ≤ dQ d
  dense : closure (Set.range dE) = Set.univ
  full : DD → SdFull l
  hr : ∀ d, (full d).D.r = n
  mark : ∀ d : DD, DatumQuotientGroup (full d).D ≃ₜ* F
  markAd : ∀ (d : DD) (x : DatumQuotientGroup (full d).D),
    ((mark d ((full d).ph x) : F) : E) = dE d * (mark d x : E) * (dE d)⁻¹
  markQ : ∀ d : DD, (full d).q = dQ d
  markCusp : ∀ (d : DD) (i : Fin n), ∃ w ∈ F,
    (fun x => ((mark d x : F) : E)) '' ((generatorClosedSubgroup (full d).D (some (Fin.cast (hr d).symm i))).map
      (QuotientGroup.mk' (sdJ (full d).D)) : Set (DatumQuotientGroup (full d).D)) =
      (fun z => w * z * w⁻¹) '' (closedCyclicSubgroup c i : Set E)
  frobCusp : ∀ (d : DD) (i : Fin n), ∃ w ∈ F, dE d * c i * (dE d)⁻¹ = w * c i ^ dQ d * w⁻¹
  wt : ∀ (d : DD) (s : ℕ), 1 ≤ s → ∀ ga ∈ F, ∀ N : Subgroup E, N ≤ F → IsOpen {x : F | (x : E) ∈ N} →
    (∀ x ∈ N, ga * dE d ^ s * x * (ga * dE d ^ s)⁻¹ ∈ N) →
    ∃ P : Polynomial ℤ, P.Monic ∧
      (∀ z ∈ (P.map (Int.castRingHom ℂ)).roots, ‖z‖ ^ 2 = (dQ d : ℝ) ^ s) ∧
      ∀ (m : ℕ) (χ : E → ZMod (l ^ m)), vcChar N χ → IsOpen {x : F | (x : E) ∈ N ∧ χ x = 0} →
        (∀ x ∈ N, ∀ i : Fin n, ∀ w : E, w * x * w⁻¹ ∈ closedCyclicSubgroup c i → χ x = 0) →
        ∀ x ∈ N, ∑ k ∈ Finset.range (P.natDegree + 1),
          (P.coeff k : ZMod (l ^ m)) * χ ((fun y => ga * dE d ^ s * y * (ga * dE d ^ s)⁻¹)^[k] x) = 0

attribute [instance] VirtualCurveGroupData.gE VirtualCurveGroupData.tE VirtualCurveGroupData.tgE VirtualCurveGroupData.cE VirtualCurveGroupData.dE' VirtualCurveGroupData.nF

def markingTransitionEquiv (V : VirtualCurveGroupData l) (e0 d : V.DD) : DatumQuotientGroup (V.full d).D ≃ₜ* DatumQuotientGroup (V.full e0).D :=
  (V.mark d).trans (V.mark e0).symm

def vcOver (V : VirtualCurveGroupData l) (e0 d : V.DD) (alp : (V.full d).D.E ≃ₜ* (V.full e0).D.E) : Prop :=
  (∀ x, sdPi (V.full e0).D (alp x) = markingTransitionEquiv V e0 d (sdPi (V.full d).D x)) ∧
    ∀ i : Fin V.n, ∃ w : (V.full e0).D.E,
      (generatorClosedSubgroup (V.full d).D (some (Fin.cast (V.hr d).symm i))).map alp.toMulEquiv.toMonoidHom =
        (generatorClosedSubgroup (V.full e0).D (some (Fin.cast (V.hr e0).symm i))).map (MulAut.conj w).toMonoidHom

def vcGOut (V : VirtualCurveGroupData l) (e0 : V.DD) : Prop :=
  ∃ (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : IsTopologicalGroup E')
    (_ : CompactSpace E') (_ : TotallyDisconnectedSpace E') (π' π'' : E' →* V.E)
    (iF : (V.full e0).D.E ≃ₜ* π'.ker),
    Continuous π' ∧ Function.Surjective π' ∧ Continuous π'' ∧
    (∀ x : (V.full e0).D.E, π'' (iF x : E') = (V.mark e0 (sdPi _ x) : V.E)) ∧
    (∀ y : E', (π' y)⁻¹ * π'' y ∈ V.F) ∧
    (∀ g : DatumQuotientGroup (V.full e0).D, ∃ y : E', π' y = (V.mark e0 g : V.E) ∧ π'' y = (V.mark e0 g : V.E) ∧
      ∀ x : (V.full e0).D.E, (iF ((V.full e0).rho g 0 x) : E') = y * (iF x : E') * y⁻¹) ∧
    (∀ (y : E') (x y' : (V.full e0).D.E), ((iF y' : π'.ker) : E') = y * (iF x : E') * y⁻¹ →
      ((V.mark e0 (sdPi _ y') : V.F) : V.E) =
        π'' y * (V.mark e0 (sdPi _ x) : V.E) * (π'' y)⁻¹) ∧
    (∀ (y : E') (o : Option (Fin (V.full e0).D.r)), ∃ f : (V.full e0).D.E,
      ∀ x ∈ generatorClosedSubgroup (V.full e0).D o, ∃ x' ∈ generatorClosedSubgroup (V.full e0).D o,
        y * (iF x : E') * y⁻¹ = (iF (f * x' * f⁻¹) : E')) ∧
    ∀ d : V.DD, ∃ alp : (V.full d).D.E ≃ₜ* (V.full e0).D.E, vcOver V e0 d alp ∧
      (generatorClosedSubgroup (V.full d).D none).map alp.toMulEquiv.toMonoidHom = generatorClosedSubgroup (V.full e0).D none ∧
      ∃ e' : E', π' e' = V.dE d ∧ π'' e' = V.dE d ∧ ∀ x : (V.full e0).D.E,
        (iF (alp ((V.full d).rho 1 1 (alp.symm x))) : E') = e' * (iF x : E') * e'⁻¹

end G
end PadicSections

end
