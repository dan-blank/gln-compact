import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.Statement
import AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelPowers

namespace PadicSections
namespace G
open B
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

def restrictAutToLayer {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (σ : twT k L A l S ≃+* twT k L A l S) (hσ : ptStab H σ) : towerLayerField H ≃+* towerLayerField H where
  toFun x := ⟨σ (x : twT k L A l S), (hσ (x : twT k L A l S)).1 x.2⟩
  invFun x := ⟨σ.symm (x : twT k L A l S), (hσ (σ.symm (x : twT k L A l S))).2
    (by rw [RingEquiv.apply_symm_apply]; exact x.2)⟩
  left_inv x := Subtype.ext (RingEquiv.symm_apply_apply σ (x : twT k L A l S))
  right_inv x := Subtype.ext (RingEquiv.apply_symm_apply σ (x : twT k L A l S))
  map_mul' x y := Subtype.ext (map_mul σ (x : twT k L A l S) (y : twT k L A l S))
  map_add' x y := Subtype.ext (map_add σ (x : twT k L A l S) (y : twT k L A l S))

def layerRestrictAut [IsAlgClosed k] {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (σ : twT k L A l S ≃+* twT k L A l S) (hσ : ptStab H σ) (Q' : ℕ) (hQ' : 0 < Q')
    (hc : ∀ c : k, σ (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c) ^ Q') :
    @ConstantPreservingAut₃ k (towerLayerField H) _ _ (layerConstantAlgebra H) :=
  letI := layerConstantAlgebra H
  { σ := restrictAutToLayer H σ hσ
    keep := fun c => ⟨c ^ Q', Subtype.ext (by
      show σ (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L (c ^ Q'))
      rw [hc, map_pow, map_pow])⟩
    keep_symm := fun c => by
      obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq c hQ'
      refine ⟨c', (RingEquiv.symm_apply_eq _).2 (Subtype.ext ?_)⟩
      show algebraMap L _ (algebraMap k L c) = σ (algebraMap L _ (algebraMap k L c'))
      rw [hc, ← map_pow, ← map_pow, hc'] }

end G
end PadicSections
