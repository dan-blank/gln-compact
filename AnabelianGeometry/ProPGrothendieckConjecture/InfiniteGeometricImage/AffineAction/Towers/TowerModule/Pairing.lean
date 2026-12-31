import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootMultiplicityStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.InnerMapStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OuterAutomorphisms.Main
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.InvariantForms.FiniteIndex
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SO.C (IsOpenInvariant)
open ProPGrothendieck.SO.U (FrattiniTowerStep FrattiniTowerIntersection)
open MulAut (conj)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {X : Subgroup Y.Q → Subgroup Y.Q} {O : Subgroup Y.Q} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]}
structure mdB (X : Subgroup Y.Q → Subgroup Y.Q) (O : Subgroup Y.Q) (I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]) : Prop where
  pa : IsDualityPairingFamily I
  oV : ∀ i, IsOpen (FrattiniTowerStep X O i : Set Y.Q)
  nV : ∀ i, ∀ y ∈ O, IsOpenInvariant (conj y) (FrattiniTowerStep X O i)
def mdF (X : Subgroup Y.Q → Subgroup Y.Q) (O : Subgroup Y.Q) (I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]) (y : Y.Q) : ℕ → FrattiniTowerIntersection X O → ℤ_[p] := fun i z => I (FrattiniTowerStep X O i) y z
theorem towerTop_le_floor (i : ℕ) : FrattiniTowerIntersection X O ≤ FrattiniTowerStep X O i := iInf_le _ i
namespace mdB
variable (B : mdB X O I)
include B
theorem ho (i : ℕ) {z : Y.Q} (h : z ∈ FrattiniTowerStep X O i) : IsZeroExtendedHom (FrattiniTowerStep X O i) (I (FrattiniTowerStep X O i) z) := ((B.pa _ (B.oV i)).1 _).2 ⟨z, h, rfl⟩
theorem an (i : ℕ) (y z : Y.Q) : I (FrattiniTowerStep X O i) y z = -I (FrattiniTowerStep X O i) z y := (B.pa _ (B.oV i)).2.1 y z
theorem F_mul {y y' : Y.Q} (h : y ∈ FrattiniTowerIntersection X O) (h' : y' ∈ FrattiniTowerIntersection X O) : mdF X O I (y * y') = mdF X O I y + mdF X O I y' := by
  funext i z
  simp only [mdF, Pi.add_apply]
  rw [B.an, B.an i y, B.an i y', (B.ho i (towerTop_le_floor i z.2)).2.2 _ (towerTop_le_floor i h) _ (towerTop_le_floor i h'), neg_add]
theorem F_one : mdF X O I 1 = 0 := by simpa using B.F_mul (one_mem _) (one_mem _)
theorem F_pow {y : Y.Q} (h : y ∈ FrattiniTowerIntersection X O) (n : ℕ) : mdF X O I (y ^ n) = n • mdF X O I y := by
  induction n with
  | zero => simpa using B.F_one
  | succ n ih => rw [pow_succ, B.F_mul (pow_mem h n) h, ih, succ_nsmul]
theorem F_cont : Continuous fun y : FrattiniTowerIntersection X O => mdF X O I y := continuous_pi fun i => continuous_pi fun z => by
  have : (fun y : FrattiniTowerIntersection X O => mdF X O I y i z) = fun y : FrattiniTowerIntersection X O => -I (FrattiniTowerStep X O i) z y := funext fun y => B.an i _ _
  rw [this]
  exact ((B.ho i (towerTop_le_floor i z.2)).1.comp continuous_subtype_val).neg
theorem cH : CompactSpace (FrattiniTowerIntersection X O) := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by
  rw [Subgroup.coe_iInf]
  exact isClosed_iInter fun i => (FrattiniTowerStep X O i).isClosed_of_isOpen (B.oV i)))
def M : Submodule ℤ_[p] (ℕ → FrattiniTowerIntersection X O → ℤ_[p]) where
  carrier := Set.range fun y : FrattiniTowerIntersection X O => mdF X O I y
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, B.F_mul a.2 b.2⟩
  zero_mem' := ⟨1, B.F_one⟩
  smul_mem' := by
    rintro c _ ⟨a, rfl⟩
    have := B.cH
    have cl : IsClosed (Set.range fun y : FrattiniTowerIntersection X O => mdF X O I y) := (isCompact_range B.F_cont).isClosed
    exact PadicInt.denseRange_natCast.induction_on (p := fun c : ℤ_[p] => c • mdF X O I a ∈ Set.range fun y : FrattiniTowerIntersection X O => mdF X O I y) c
      (cl.preimage (f := fun c : ℤ_[p] => c • mdF X O I a) (by fun_prop)) fun n => ⟨a ^ n, by simpa [Nat.cast_smul_eq_nsmul] using B.F_pow a.2 n⟩
def f (y : FrattiniTowerIntersection X O) : B.M := ⟨mdF X O I y, y, rfl⟩
def s (m : B.M) : FrattiniTowerIntersection X O := Classical.choose m.2
theorem s_f (m : B.M) : B.f (B.s m) = m := Subtype.ext (Classical.choose_spec m.2)
theorem s_ap (m : B.M) (i : ℕ) (z : FrattiniTowerIntersection X O) : m.1 i z = I (FrattiniTowerStep X O i) (B.s m) z := congrFun (congrFun (congrArg Subtype.val (B.s_f m)).symm i) z
theorem K (i : ℕ) (m m' : B.M) : m.1 i (B.s m') = -(m'.1 i (B.s m)) := by rw [B.s_ap m, B.s_ap m', B.an]
end mdB
end ProPGrothendieck.SO.A.B
