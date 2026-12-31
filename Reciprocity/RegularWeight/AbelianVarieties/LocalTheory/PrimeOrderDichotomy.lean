import Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.Defs
import Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectDescent
import Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyCriterion
import Functoriality.SmallRank.ModuliSpaces.HeckeAction.IsogenyLifting
import Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.Statements
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.PointsAtPlaceDichotomy
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.PlacesAboveResidueChar _root_.IwahoriModel.OrderActionQuasiInverse _root_.IwahoriModel.IsogenyDegreeFrobenius
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
theorem perf (hl : (L.l : κ) = 0) : Function.Bijective (fun y : κ => y ^ L.l) := by
  have : Fact L.l.Prime := ⟨L.prime⟩
  have : CharP κ L.l := (CharP.charP_iff_prime_eq_zero L.prime).2 hl
  have h := bijective_frobenius κ L.l
  rwa [show (frobenius κ L.l : κ → κ) = fun y => y ^ L.l from funext fun y => frobenius_def L.l y] at h
section twist
variable (K : LocalIsogenyCalculus) (hl : (L.l : κ) = 0)
include K hl
variable {n : ℕ} {X X' Y Y' : AbelianSchemeWithAction O κ g}
theorem isLinearQuasiInvertible_frobenius (τ : L.FrobeniusTwistData₃ n X X') : IsLinearQuasiInvertible τ.F := ((K.tw O W L g κ hl).2.2 n X X' τ).1
theorem isLinearQuasiInvertible_verschiebung (τ : L.FrobeniusTwistData₃ n X X') : IsLinearQuasiInvertible τ.V := ((K.tw O W L g κ hl).2.2 n X X' τ).2.1
end twist
section points
variable {R : Type} [CommRing R]
theorem pow_annihilates_of_le {X : AbelianSchemeWithAction O R g} {w : W} {S : SmallScheme₄} {t : S ⟶ Sp R} {x : X.X.Pt t} {n m : ℕ} (h : n ≤ m)
    (a : L.l ^ n • x = 0) (b : orderActionOnPoints X.i ((1 - L.e w) ^ n) x = 0) :
    L.l ^ m • x = 0 ∧ orderActionOnPoints X.i ((1 - L.e w) ^ m) x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨by rw [pow_add, mul_comm, mul_smul, a, smul_zero], ?_⟩
  rw [pow_add, mul_comm, pt_mul, b]; exact map_zero _
theorem primaryAt_zero (X : AbelianSchemeWithAction O R g) (w : W) {S : SmallScheme₄} {t : S ⟶ Sp R} : L.IsPrimaryPoint X w (0 : X.X.Pt t) :=
  ⟨0, smul_zero _, map_zero _⟩
theorem primaryAt_sub_schemePoint {X : AbelianSchemeWithAction O R g} {w : W} {S : SmallScheme₄} {t : S ⟶ Sp R} {x y : X.X.Pt t} (hx : L.IsPrimaryPoint X w x)
    (hy : L.IsPrimaryPoint X w y) : L.IsPrimaryPoint X w (x - y) := by
  obtain ⟨n, a, b⟩ := hx
  obtain ⟨m, c, d⟩ := hy
  obtain ⟨a', b'⟩ := pow_annihilates_of_le L (Nat.le_add_right n m) a b
  obtain ⟨c', d'⟩ := pow_annihilates_of_le L (Nat.le_add_left m n) c d
  refine ⟨n + m, by rw [smul_sub, a', c', sub_zero], ?_⟩
  rw [IsogenyPointLifting.orderActionOnPoints_eq_actHom, map_sub, ← IsogenyPointLifting.orderActionOnPoints_eq_actHom, ← IsogenyPointLifting.orderActionOnPoints_eq_actHom, b', d', sub_zero]
theorem primaryAt_map_of_orderLinear {X Y : AbelianSchemeWithAction O R g} {f : Hom X.X Y.X} (hf : IsOrderLinearHom X.i Y.i f) {w : W} {S : SmallScheme₄} {t : S ⟶ Sp R}
    {x : X.X.Pt t} (hx : L.IsPrimaryPoint X w x) : L.IsPrimaryPoint Y w (Hom.app f t x) := by
  obtain ⟨n, a, b⟩ := hx
  exact ⟨n, by rw [← map_nsmul, a, map_zero], by rw [← IsogenyPointLifting.isOrderLinearHom_app hf, b, map_zero]⟩
theorem lin_act (X : AbelianSchemeWithAction O R g) (b : O) : IsOrderLinearHom X.i X.i (End.h (X.i b)) := fun b' => by
  rw [← act_mul, ← act_mul, mul_comm]
theorem lin_id (X : AbelianSchemeWithAction O R g) : IsOrderLinearHom X.i X.i (Hom.id X.X) := fun b' => by rw [Hom.comp_id, Hom.id_comp]
theorem primaryAt_action_schemePoint {X : AbelianSchemeWithAction O R g} {w : W} {S : SmallScheme₄} {t : S ⟶ Sp R} {x : X.X.Pt t} (hx : L.IsPrimaryPoint X w x) (b : O) :
    L.IsPrimaryPoint X w (orderActionOnPoints X.i b x) := primaryAt_map_of_orderLinear L (lin_act X b) hx
theorem unitAt_pow (w : W) {b : O} (h : L.IsUnitAtPlace w b) (k : ℕ) : L.IsUnitAtPlace w (b ^ k) := by
  induction k with
  | zero => simpa using unitAt_one₂ L w
  | succ k ih => rw [pow_succ]; exact unitAt_mul₂ L w ih h
end points
section dg
variable (K : LocalIsogenyCalculus)
include K
variable {X Y Z : AbelianSchemeWithAction O κ g}
theorem degreeAt_action_zero_of_unitAt (w : W) {b : O} (hU : L.IsUnitAtPlace w b) : L.HasKernelDegreeAtPlace w (End.h (X.i b)) 0 :=
  (K.dg O W L g κ w X X X _ (q_act X (ne_zero_of_unitAt L w hU))).2.2.2.2.2 b hU
theorem dvdAt_id_of_degreeAt_zero (w : W) {f : Hom X.X Y.X} (hf : IsLinearQuasiInvertible f) (h : L.HasKernelDegreeAtPlace w f 0) : L.DividesAtPlace w f (Hom.id X.X) :=
  ((K.dg O W L g κ w X Y X f hf).2.2.2.2.1).1 h
theorem unit_inj (w : W) {b : O} (hU : L.IsUnitAtPlace w b) {T : Type} [CommRing T] [Algebra κ T] {x : X.X.P T}
    (hp : L.IsPrimaryPoint X w x) (h0 : orderActionOnPoints X.i b x = 0) : x = 0 := by
  have dv := dvdAt_id_of_degreeAt_zero L K w (q_act X (ne_zero_of_unitAt L w hU)) (degreeAt_action_zero_of_unitAt L K w hU)
  have := (kernelAt_le_of_dividesAt L (lin_id X) dv T x ⟨h0, hp⟩).1
  rwa [Hom.app_id] at this
end dg
section pts
variable (K : LocalIsogenyCalculus)
theorem lie_ex (X : AbS κ g) : Nonempty X.Lie := (lieEx_holds κ g X).1
theorem pt_surj {X Y : AbS κ g} (f : Hom X Y) (hq : HasQuasiInverse f) (y : Y.P κ) : ∃ x : X.P κ, Hom.app f _ x = y := by
  obtain ⟨ψ, n, hn, e⟩ := hq
  obtain ⟨-, -, hs⟩ := (isogOf_holds κ g X Y f ψ n hn e).1
  exact HeckeRelationIntegrality.lift_pt f y (IsLocalRing.closedPoint κ) (hs.surj _)
theorem nsmul_id_apply_point {R : Type} [CommRing R] {X : AbS R g} (N : ℕ) {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.Pt t) :
    Hom.app (N • Hom.id X) t x = N • x := by
  induction N with
  | zero => rw [zero_smul, zero_smul]; exact Hom.app_zero t x
  | succ N ih => rw [succ_nsmul, Hom.add_app, ih, Hom.app_id, succ_nsmul]
include K
theorem frob_inj {X X' : AbelianSchemeWithAction O κ g} (hl : (L.l : κ) = 0) (τ : L.FrobeniusTwistData₃ 1 X X') (x : X.X.P κ)
    (h : Hom.app τ.F _ x = 0) : x = 0 := by
  have e1 := τ.frob κ τ.σ x τ.hσ
  have e0 := τ.frob κ τ.σ (0 : X.X.P κ) τ.hσ
  rw [h] at e1
  rw [map_zero] at e0
  have hb : Function.Bijective τ.σ := by
    have := perf L hl
    convert this using 2 with y
    rw [τ.hσ, pow_one]
  have : IsIso (CommRingCat.ofHom τ.σ) := (RingEquiv.ofBijective τ.σ hb).toCommRingCatIso.isIso_hom
  exact Subtype.ext ((cancel_epi (spm τ.σ)).1 (e1.symm.trans e0))
end pts
end IwahoriModel.PointsAtPlaceDichotomy
end
end
