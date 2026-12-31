import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Splittings.MinimalIdeal
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.InverseCharacter

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction Module
open ProPGrothendieck.SO.C (IsOpenInvariant)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open MulAut (conj)
open scoped commutatorElement
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {V W : Subgroup Y.Q} {u : MulAut Y.Q} {k' : V → V}
variable {X : Subgroup Y.Q → Subgroup Y.Q} {O : Subgroup Y.Q} {a b : MulAut Y.Q}
theorem t1_cc (y : Y.Q) : Continuous (conj y) := show Continuous fun z => y * z * y⁻¹ by fun_prop
theorem t1_mk (e : IsOpenInvariant a V) : V.map a.toMonoidHom = V := Subgroup.ext fun y => ⟨fun ⟨z, m, o⟩ => o ▸ (e.2 z).2 m, fun m => ⟨a⁻¹ y, (e.inv.2 y).2 m, a.apply_symm_apply y⟩⟩
theorem preserves_of_map_eq (o : IsOpen (V : Set Y.Q)) (e : V.map a.toMonoidHom = V) : IsOpenInvariant a V := ⟨o, fun y => ⟨fun m => let ⟨z, n, w⟩ := e.ge m; (show z = y from a.injective w) ▸ n, fun m => e.le ⟨y, m, rfl⟩⟩⟩
theorem preservesSubgroupFamily_mul (c : Continuous b) (s : PreservesSubgroupFamily X a) (t : PreservesSubgroupFamily X b) : PreservesSubgroupFamily X (a * b) := fun U o y m => by
  have o' : IsOpen (U.map b.toMonoidHom : Set Y.Q) := by
    convert o.preimage (C.continuous_inv_mulAut_of_t2 c) using 1
    exact Set.ext fun y => ⟨fun ⟨z, m, w⟩ => by rw [← w]; simpa using m, fun m => ⟨b⁻¹ y, m, b.apply_symm_apply y⟩⟩
  have := s _ o' _ (t U o y m)
  rwa [Subgroup.map_map] at this
theorem preservesSubgroupFamily_pow (c : Continuous a) (s : PreservesSubgroupFamily X a) (n : ℕ) : PreservesSubgroupFamily X (a ^ n) := by
  induction n with
  | zero => exact fun U _ y m => (congrArg X U.map_id).ge m
  | succ n i => exact pow_succ a n ▸ preservesSubgroupFamily_mul c i s
theorem preserves_conj_of_mem (o : IsOpen (O : Set Y.Q)) {q : Y.Q} (m : q ∈ O) : IsOpenInvariant (conj q) O := ⟨o, fun y => ⟨fun b => by simpa [mul_assoc] using O.mul_mem (O.mul_mem (inv_mem m) b) m, fun b => mul_mem (mul_mem m b) (inv_mem m)⟩⟩
end ProPGrothendieck.SO.U
