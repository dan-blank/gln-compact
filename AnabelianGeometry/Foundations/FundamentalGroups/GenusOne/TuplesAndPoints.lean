import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.CuspPairs

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace GenusOneDeterminantLaw

open HR B GenusOneLevelSubgroup

def DatTri (p l : ℕ) [Fact l.Prime] {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* HE.GK K) {n : ℕ} (c : Fin n → π.ker) (h0 : 0 < n)
    (la : π.ker →* Multiplicative (Fin 2 → ℤ_[l])) {L A : Type} [Field L] [Field A]
    [Algebra (kF (K := K) p) L] [Algebra L A] (S : Fin n → HPlace (kF (K := K) p) L)
    (al : towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range S) ≃ₜ* π.ker) (j : Fin n) (b : ℕ)
    (W Ws : towerPlace (kF (K := K) p) L A l (Set.range S))
    (Tr : Tri (kF (K := K) p) (kernelFixedField₂ ((laM l la b).comp al.toMulEquiv.toMonoidHom)) (Fin 2 → ZMod (l ^ b))) :
    Prop :=
  IsTwoCuspLayerTriple S ⟨0, h0⟩ j ((laM l la b).comp al.toMulEquiv.toMonoidHom) W Ws Tr ∧
  (twStab W).map al.toMulEquiv.toMonoidHom = (Subgroup.zpowers (c ⟨0, h0⟩)).topologicalClosure ∧
  (⟨0, h0⟩ ≠ j → (twStab Ws).map al.toMulEquiv.toMonoidHom = (Subgroup.zpowers (c j)).topologicalClosure)

def Pts (p l : ℕ) [Fact l.Prime] {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* HE.GK K) {n : ℕ} (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K))
    (la : π.ker →* Multiplicative (Fin 2 → ℤ_[l])) (h0 : 0 < n) (b0 : ℕ)
    {L A : Type} [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (W : towerPlace (HE.Cl K) L A l (Set.range S)) (GN : Subgroup (HE.GK K))
    (ze : ℕ → kF (K := K) p) (lamN : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) →* Multiplicative (Fin 2 → ZMod (l ^ b0)))
    (zN : (Fin 2 → ZMod (l ^ b0)) → Option (HE.Cl K)) (G' : Subgroup (HE.GK K))
    (Wj : Fin n → towerPlace (HE.Cl K) L A l (Set.range S)) (w : Fin n → Tri (HE.Cl K) (kernelFixedField₂ lamN) (Fin 2 → ZMod (l ^ b0))) :
    Prop :=
  G' ≤ GN ∧ G'.Normal ∧ IsOpen (G' : Set (HE.GK K)) ∧
  (∀ g ∈ G', ∃ e : E, π e = g ∧
    (∀ f : π.ker, laM l la b0 ⟨e * f.1 * e⁻¹, (MonoidHom.normal_ker π).conj_mem f.1 f.2 e⟩ = laM l la b0 f) ∧
    ∀ i, ∃ x ∈ LevelSubgroup₆ c (l ^ b0),
      (MulAut.conj e • ((Subgroup.zpowers (c i)).topologicalClosure.map π.ker.subtype)) =
        MulAut.conj (x : E) • ((Subgroup.zpowers (c i)).topologicalClosure.map π.ker.subtype)) ∧
  (∀ j, IsTwoCuspLayerTriple S ⟨0, h0⟩ j lamN W (Wj j) (w j)) ∧
  (∀ j, ⟨0, h0⟩ ≠ j → twOverSet (HE.Cl K) L {S j} _ (Wj j).1) ∧
  (∀ g ∈ G', ∀ j ta, Option.map (⇑g) ((w j).z ta) = (w j).z ta) ∧
  ∀ g ∈ G', ∀ N₁ : Subgroup (HE.GK K), N₁.Normal → IsOpen (N₁ : Set (HE.GK K)) →
  ∀ T : Set (ValuationSubring K), T.Finite →
  ∃ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S₀, HE.below u ∉ T ∧ ∃ h ∈ G', g⁻¹ * h ∈ N₁ ∧ ∃ D : ℕ, HE.Fr p h u D ∧
  ∃ (d : ℕ) (L' A' : Type) (_ : Field L') (_ : Field A') (_ : Algebra (kF (K := K) p) L') (_ : Algebra L' A')
    (S' : Fin n → HPlace (kF (K := K) p) L') (al : towerGaloisGroup₂ (kF (K := K) p) L' A' l (Set.range S') ≃ₜ* π.ker)
    (ph : twT (kF (K := K) p) L' A' l (Set.range S') ≃+* twT (kF (K := K) p) L' A' l (Set.range S')) (e : E),
    GenusOneDatumAtPlace p l π c u d S' al ph e ∧
  ∃ (W' : towerPlace (kF (K := K) p) L' A' l (Set.range S')) (Wj' : Fin n → towerPlace (kF (K := K) p) L' A' l (Set.range S'))
    (wu : Fin n → Tri (kF (K := K) p) (kernelFixedField₂ ((laM l la b0).comp al.toMulEquiv.toMonoidHom)) (Fin 2 → ZMod (l ^ b0)))
    (zeu : ℕ → kF (K := K) p) (si : kF (K := K) p ≃+* kF (K := K) p),
    (∀ j, DatTri p l π c h0 la S' al j b0 W' (Wj' j) (wu j)) ∧ HasTameValue W' (al.symm (c ⟨0, h0⟩)) zeu ∧
    (∀ j, si (zeu j) = ze j) ∧
    (∃ zu : (Fin 2 → ZMod (l ^ b0)) → Option (kF (K := K) p),
      (∀ ta, GenusZeroPrimeToP.RedEq p u (zN ta) (zu ta)) ∧ ∀ ta, zu ta = ((wu ⟨0, h0⟩).z ta).map si) ∧
    ∀ j, ⟨0, h0⟩ ≠ j → ∃ wj : (Fin 2 → ZMod (l ^ b0)) → Option (kF (K := K) p),
      (∀ ta, GenusZeroPrimeToP.RedEq p u ((w j).z ta) (wj ta)) ∧ ∀ ta, wj ta = ((wu j).z ta).map si

end GenusOneDeterminantLaw
end G
end PadicSections
