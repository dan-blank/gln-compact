import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.VirtualCurves.GroupInduction

noncomputable section

namespace PadicSections
namespace G

open HR

variable {K : Type} [Field K]

def vcPts (p : ℕ) {n r : ℕ} (a : Fin n → Option (kF (K := K) p)) (P : Fin r → kF (K := K) p) :
    Fin (n + r) → Option (kF (K := K) p) :=
  Fin.append a (fun j => some (P j))

def vcOverA (p : ℕ) {n : ℕ} (Fm : PlaceCalculusFamily K) (hn : Fm.n = n) (s : ValuationSubring (HE.Cl K))
    (a : Fin n → Option (kF (K := K) p)) : Prop :=
  ∀ i, Option.map Subtype.val (a i) = Fm.a s (Fin.cast hn.symm i)

structure VcTow (p l n : ℕ) (K : Type) [Field K] (E0 : Type) [Group E0] [TopologicalSpace E0]
    [IsTopologicalGroup E0] (π : E0 →* HE.GK K) (c0 : Fin n → π.ker) (S : Set (ValuationSubring K))
    (Fm : PlaceCalculusFamily K) (hn : Fm.n = n)
    (als : ∀ s : ValuationSubring (HE.Cl K), s ∈ Fm.PL → ∀ a : Fin n → Option (kF (K := K) p),
      vcOverA p Fm hn s a → MarkedLineGaloisGroup l a ≃ₜ* π.ker) (Gp : Subgroup (HE.GK K)) where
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
  Wt : ∀ (r : ℕ) (x : PlaceDegreeTuple K r) (a : Fin n → Option (kF (K := K) p)) (P : Fin r → kF (K := K) p),
    (MarkedLineGaloisGroup l (vcPts p a P) ≃ₜ* (pr r).ker) → (MarkedLineTower l (vcPts p a P) ≃+* MarkedLineTower l (vcPts p a P)) →
    E (r + 1) → Prop

attribute [instance] VcTow.g VcTow.t VcTow.tg VcTow.cp VcTow.td

end G
end PadicSections

end
