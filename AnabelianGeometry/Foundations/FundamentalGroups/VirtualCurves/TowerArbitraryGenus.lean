import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.VirtualCurves.TowerGenusZero
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData
import AnabelianGeometry.Foundations.Assembly.FiniteClasses.AbstractFrame

noncomputable section

namespace PadicSections
namespace G

open B HR FrattiniFrame
open Pointwise

variable {K : Type} [Field K]

structure CurveFamilyAnyGenus (p l n : ℕ) (K : Type) [Field K] {E0 : Type} [Group E0] [TopologicalSpace E0]
    (π : E0 →* HE.GK K) where
  g : ℕ
  L : ValuationSubring (HE.Cl K) → Type
  A : ValuationSubring (HE.Cl K) → Type
  [fL : ∀ s, Field (L s)]
  [fA : ∀ s, Field (A s)]
  [aL : ∀ s, Algebra (kF (K := K) p) (L s)]
  [aA : ∀ s, Algebra (L s) (A s)]
  S : ∀ s, Fin n → HPlace (kF (K := K) p) (L s)
  al : ∀ s, towerGaloisGroup₂ (kF (K := K) p) (L s) (A s) l (Set.range (S s)) ≃ₜ* π.ker
  tr : ∀ (g : HE.GK K) (s s' : ValuationSubring (HE.Cl K)), HE.act g s = s' → L s ≃+* L s'

attribute [instance] CurveFamilyAnyGenus.fL CurveFamilyAnyGenus.fA CurveFamilyAnyGenus.aL CurveFamilyAnyGenus.aA

variable {p l n : ℕ} {E0 : Type} [Group E0] [TopologicalSpace E0] [IsTopologicalGroup E0]
  {π : E0 →* HE.GK K}

abbrev PlaceTuplePoints (C : CurveFamilyAnyGenus p l n K π) (r : ℕ) : Type :=
  Σ s : ValuationSubring (HE.Cl K), ℕ × (Fin r → HPlace (kF (K := K) p) (C.L s))

abbrev puncturedTowerField (C : CurveFamilyAnyGenus p l n K π) (s : ValuationSubring (HE.Cl K)) {r : ℕ}
    (P : Fin r → HPlace (kF (K := K) p) (C.L s)) :
    IntermediateField (C.L s) (C.A s) :=
  twT (kF (K := K) p) (C.L s) (C.A s) l (labelledPlaces (C.S s) P)

abbrev puncturedTowerGaloisGroup (C : CurveFamilyAnyGenus p l n K π) (s : ValuationSubring (HE.Cl K)) {r : ℕ}
    (P : Fin r → HPlace (kF (K := K) p) (C.L s)) : Type :=
  towerGaloisGroup₂ (kF (K := K) p) (C.L s) (C.A s) l (labelledPlaces (C.S s) P)

structure VcTowG (p l n : ℕ) (K : Type) [Field K] (E0 : Type) [Group E0] [TopologicalSpace E0]
    [IsTopologicalGroup E0] (π : E0 →* HE.GK K) (c0 : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))) (C : CurveFamilyAnyGenus p l n K π) (Gp : Subgroup (HE.GK K)) where
  E : ℕ → Type
  [g : ∀ r, Group (E r)] [t : ∀ r, TopologicalSpace (E r)] [tg : ∀ r, IsTopologicalGroup (E r)]
  [cp : ∀ r, CompactSpace (E r)] [td : ∀ r, TotallyDisconnectedSpace (E r)]
  isOpen_subgroup : IsOpen (Gp : Set (HE.GK K))
  q : Gp →* E 0
  qc : Continuous q
  qs : Function.Surjective q
  pr : ∀ r, E (r + 1) →* E r
  projectionProperty : ∀ r, Continuous (pr r)
  projectionDatum : ∀ r, Function.Surjective (pr r)
  c : ∀ r, Fin (n + r) → (pr r).ker
  fil : ∀ r, (pr (r + 1)).ker →* (pr r).ker
  fil_continuous : ∀ r, Continuous (fil r)
  fil_last : ∀ r, fil r (c (r + 1) (Fin.last (n + r))) = 1
  fil_cast : ∀ r (i : Fin (n + r)), fil r (c (r + 1) (Fin.castSucc i)) = c r i
  q1 : π.ker ≃ₜ* (pr 0).ker
  q1c : ∀ i, q1 (c0 i) = c 0 i
  qq : Subgroup.comap π Gp →* E 1
  liftMap_continuous : Continuous qq
  proj_liftMap : ∀ e : Subgroup.comap π Gp, pr 0 (qq e) = q ⟨π e, e.2⟩
  liftMap_of_mem_ker : ∀ (e : Subgroup.comap π Gp) (he : π e = 1), ((qq e : E 1)) = (q1 ⟨e, he⟩ : E 1)
  qInert : ∀ (g : Gp) (s : ValuationSubring (HE.Cl K)), s ≠ ⊤ → HE.below s ∉ S →
    HE.InertAt (g : HE.GK K) s → q g = 1
  qGeo : ∀ g : Gp, q g = 1 → (∀ z : kF (K := K) p, (g : HE.GK K) (z : HE.Cl K) = z) ∧
    ∀ e : E0, π e = g → ∃ f ∈ π.ker, ∀ x ∈ π.ker, e * x * e⁻¹ = f * x * f⁻¹
  filOnto : ∀ r, Function.Surjective (fil r)
  filKer : ∀ r, (fil r).ker =
    (Subgroup.normalClosure ({c (r + 1) (Fin.last (n + r))} : Set (pr (r + 1)).ker)).topologicalClosure
  fl : ∀ r, E (r + 2) →* E (r + 1)
  auxiliary_property₃ : ∀ r, Continuous (fl r)
  kernel_auxiliary_relation : ∀ r (x : (pr (r + 1)).ker), fl r x = (fil r x : E (r + 1))
  filtration_projection_compat : ∀ r (y : E (r + 2)), pr r (fl r y) = pr r (pr (r + 1) y)
  keeps : ∀ r (y : E (r + 1)) (i : Fin (n + r)), ∃ f ∈ (pr r).ker,
    (fun z => y * z * y⁻¹) '' (closedCyclicSubgroup (fun j => ((c r j : (pr r).ker) : E (r + 1))) i : Set (E (r + 1))) =
      (fun z => f * z * f⁻¹) '' (closedCyclicSubgroup (fun j => ((c r j : (pr r).ker) : E (r + 1))) i : Set (E (r + 1)))
  Wt : ∀ (r : ℕ) (x : PlaceTuplePoints C r), (puncturedTowerGaloisGroup (l := l) C x.1 x.2.2 ≃ₜ* (pr r).ker) →
    (puncturedTowerField (l := l) C x.1 x.2.2 ≃+* puncturedTowerField (l := l) C x.1 x.2.2) → E (r + 1) → Prop

attribute [instance] VcTowG.g VcTowG.t VcTowG.tg VcTowG.cp VcTowG.td

end G
end PadicSections

end
