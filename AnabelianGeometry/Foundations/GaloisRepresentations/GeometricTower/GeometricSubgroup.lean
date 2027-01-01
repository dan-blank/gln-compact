import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.Defs
import AnabelianGeometry.Foundations.Assembly.Reconstruction.Main

noncomputable section

namespace PadicSections
namespace G

open GeometricTowerFields

theorem galois_apply_mem_constants₃ {p : ℕ} {K : Type} [Field K] (σ : HE.GK K) {x : HE.Cl K}
    (hx : x ∈ HE.kSet (K := K) p) : σ x ∈ HE.kSet (K := K) p := by
  obtain ⟨n, hn, h⟩ := hx
  exact ⟨n, hn, by rw [← map_pow, h]⟩

def GeometricSubgroup₂ (p : ℕ) (K : Type) [Field K] : Subgroup (HE.GK K) where
  carrier := {g | ∀ x ∈ HE.kSet (K := K) p, g x = x}
  one_mem' := fun x _ => rfl
  mul_mem' := fun {a b} ha hb x hx => by
    rw [AlgEquiv.mul_apply, hb x hx, ha x hx]
  inv_mem' := fun {a} ha x hx => by
    have h := ha x hx
    rw [AlgEquiv.aut_inv]
    conv_lhs => rw [← h]
    exact a.symm_apply_apply x

instance geometricSubgroup₂_normal (p : ℕ) (K : Type) [Field K] : (GeometricSubgroup₂ p K).Normal where
  conj_mem := fun n hn g x hx => by
    have h1 : g⁻¹ x ∈ HE.kSet (K := K) p := galois_apply_mem_constants₃ g⁻¹ hx
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hn _ h1, ← AlgEquiv.mul_apply, mul_inv_cancel]
    rfl

end G
end PadicSections
