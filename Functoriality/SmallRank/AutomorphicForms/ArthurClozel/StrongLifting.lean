import Functoriality.SmallRank.GaloisRepresentations.Basics.Main
import Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FieldIsomorphismTransport
import Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
import Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
open NumberField Matrix
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL.ArthurClozelStrongLifting
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem tw_tw (π : Cusp K (Fin n)) (z z' : ℂ) : (π.twAbs z).twAbs z' = π.twAbs (z + z') := Subtype.ext (by
  rw [Cusp.twAbs_val, Cusp.twAbs_val, Cusp.twAbs_val, ← Submodule.map_comp]
  congr 1; ext f g; simp [mulFn, Complex.cpow_add _ _ (idelicNorm_ne_zero _)]; ring)
theorem tw_zero (π : Cusp K (Fin n)) : π.twAbs 0 = π := Subtype.ext (by
  rw [Cusp.twAbs_val]
  exact (congrArg (fun f => Submodule.map f _) (LinearMap.ext fun f => funext fun g => by simp [mulFn])).trans
    (Submodule.map_id _))
theorem tw_neg (π : Cusp K (Fin n)) (x : ℝ) : (π.twAbs x).twAbs (-x : ℝ) = π := by simp [tw_tw, tw_zero]
theorem tw_comm (π : Cusp K (Fin n)) (η : Hecke K) (z : ℂ) : (π.twAbs z).tw η = (π.tw η).twAbs z := Subtype.ext (by
  rw [Cusp.twAbs_val, Cusp.tw_val, Cusp.tw_val, Cusp.twAbs_val, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1; ext f g; simp [mulFn]; ring)
theorem cusp_conj_val (π : Cusp K (Fin n)) (σ : K ≃+* K) : (π.cj σ).1 = π.1.map (LinearMap.funLeft ℂ ℂ (cjG σ)) :=
  (isConj_iff σ).1 (π.isConj_cusp_conj σ)
theorem cusp_conj_twAbs (π : Cusp K (Fin n)) (σ : K ≃+* K) (z : ℂ) : (π.twAbs z).cj σ = (π.cj σ).twAbs z := Subtype.ext (by
  rw [cusp_conj_val, Cusp.twAbs_val, Cusp.twAbs_val, cusp_conj_val, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1; ext f g; simp [mulFn, LinearMap.funLeft_apply, adelicDet_adelicTransport, idelicNorm_ideleTransport])
theorem unitary_cj_of_unitary {π : Cusp K (Fin n)} (h : π.Unitary) (σ : K ≃+* K) : (π.cj σ).Unitary :=
  h.imp fun s h => ⟨h.1, fun φ hφ t g => by
    rw [cusp_conj_val] at hφ
    obtain ⟨ψ, hψ, rfl⟩ := hφ
    simp [LinearMap.funLeft_apply, adelicTransport_mul, adelicTransport_adelicScalar, ideleTransport_archIdele, h.2 ψ hψ]⟩
variable (B : Bas)
include B
end
theorem restrictParameter_shift (x y : Pt) (s : G) (c : ℝ) (φ : Par x) : resP x y s (shift c φ) = shift c (resP x y s φ) := by
  unfold resP SymmetricPowerDeduction.Loc.shift
  rw [Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr fun a _ => (Multiset.map_map (fun a : (locOf y).Irr × ℝ => (a.1, a.2 + c))
    (fun c : (locOf y).Irr => (c, a.2)) (restrictIndecomposable x y s a.1)).symm
theorem multiset_map_finset_sum₂₁ {I α β : Type} (s : Finset I) (T : I → Multiset α) (f : α → β) :
    (∑ i ∈ s, T i).map f = ∑ i ∈ s, (T i).map f := map_sum (Multiset.mapAddMonoidHom f) T s
variable (K : GaloisRepresentationFacts) (B : Bas) {k k' : Fld} [NumberField k] [NumberField k'] {n m d : ℕ}
include K B
end AutomorphicRepresentationsGL.ArthurClozelStrongLifting
