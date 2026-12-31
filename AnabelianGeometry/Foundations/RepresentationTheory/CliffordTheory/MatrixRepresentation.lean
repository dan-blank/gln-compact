import Mathlib

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Module

theorem charpoly_eq_charpoly_restrict_mul_charpoly_mapQ {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (W : Submodule k V) (e : V →ₗ[k] V) (he : W ≤ W.comap e) :
    e.charpoly = (e.restrict he).charpoly * (W.mapQ W e he).charpoly := by
  classical
  let bW := Module.finBasis k W
  let bQ := Module.finBasis k (V ⧸ W)
  let b := Module.Basis.sumQuot bW bQ
  let A := LinearMap.toMatrix bW bW (e.restrict he)
  let B : Matrix (Fin (finrank k W)) (Fin (finrank k (V ⧸ W))) k := Matrix.of fun i l ↦
    (b.repr (e (b (Sum.inr l)))) (Sum.inl i)
  let D := LinearMap.toMatrix bQ bQ (W.mapQ W e he)
  have h : LinearMap.toMatrix b b e = Matrix.fromBlocks A B 0 D := by
    ext u v
    cases u with
    | inl i =>
      cases v with
      | inl k =>
        simp only [b, Module.Basis.sumQuot_inl, Matrix.fromBlocks_apply₁₁, A, LinearMap.toMatrix_apply]
        apply Module.Basis.sumQuot_repr_inl_of_mem
      | inr l => simp [b, LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, B]
    | inr j =>
      cases v with
      | inl k =>
        suffices W.mkQ (e (bW k)) = 0 by simp [LinearMap.toMatrix_apply, b, this]
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
        exact he (Submodule.coe_mem (bW k))
      | inr l =>
        simp only [LinearMap.toMatrix_apply, Module.Basis.sumQuot_repr_inr,
          Matrix.fromBlocks_apply₂₂, b, D]
        rw [← Module.Basis.sumQuot_inr bW bQ l, W.mapQ_apply]
        simp
  rw [← LinearMap.charpoly_toMatrix e b, h, Matrix.charpoly_fromBlocks_zero₂₁,
    LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix]

end GreenBrauerCharacters
end G
end PadicSections
