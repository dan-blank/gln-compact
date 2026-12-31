import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.LayerStabilizers.ConjugacyClasses
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.GaloisOverBase
import AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.ValuationSubringExtension

noncomputable section

namespace PadicSections
namespace G
namespace LimitLayerStabilizers

open B LabelledGroupData UltralimitFunctionField

variable {K F E : Type} [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] {l : ℕ}
  {S : Set (HPlace K F)}

theorem stab_conj (σ : towerGaloisGroup₂ K F E l S) (W0 W : towerPlace K F E l S)
    (h : ∀ a, a ∈ W.1 ↔ σ.symm a ∈ W0.1) : twStab W = conjSubgroup σ (twStab W0) := by
  ext τ
  unfold conjSubgroup
  rw [Subgroup.mem_map_equiv]
  show (∀ a, τ a ∈ W.1 ↔ a ∈ W.1) ↔ ∀ a, ((MulAut.conj σ).symm τ) a ∈ W0.1 ↔ a ∈ W0.1
  simp only [MulAut.conj_symm_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv]
  constructor
  · intro hτ b
    have := hτ (σ b)
    rw [h, h, AlgEquiv.symm_apply_apply] at this
    exact this
  · intro hτ a
    rw [h, h]
    have := hτ (σ.symm a)
    rwa [AlgEquiv.apply_symm_apply] at this

def galoisActPlace (σ : towerGaloisGroup₂ K F E l S) (W : towerPlace K F E l S) : towerPlace K F E l S :=
  ⟨W.1.comap σ.symm.toRingHom, fun h => W.2.1 (by
      ext a
      constructor
      · intro _; trivial
      · intro _
        have : σ a ∈ W.1.comap σ.symm.toRingHom := by rw [h]; trivial
        simpa using this),
    fun c => by
      show σ.symm (algebraMap F _ (algebraMap K F c)) ∈ W.1
      rw [AlgEquiv.commutes]
      exact W.2.2 c⟩

theorem galoisActPlace_mem (σ : towerGaloisGroup₂ K F E l S) (W : towerPlace K F E l S) (a) :
    a ∈ (galoisActPlace σ W).1 ↔ σ.symm a ∈ W.1 := Iff.rfl

theorem galoisActPlace_comap (σ : towerGaloisGroup₂ K F E l S) (W : towerPlace K F E l S) :
    (galoisActPlace σ W).1.comap (algebraMap F _) = W.1.comap (algebraMap F _) := by
  ext a
  show σ.symm (algebraMap F _ a) ∈ W.1 ↔ algebraMap F _ a ∈ W.1
  rw [AlgEquiv.commutes]

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p m b n : ℕ}
  (S' : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S' c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

end LimitLayerStabilizers
end G
end PadicSections
