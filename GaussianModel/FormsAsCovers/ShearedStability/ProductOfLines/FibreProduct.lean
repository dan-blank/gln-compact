import GaussianModel.FormsAsCovers.ShearedStability.ProductOfLines.Main

noncomputable section

namespace FormsAsCovers.Shear
open CategoryTheory Limits Finset Real Filter Topology RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing
open scoped UpperHalfPlane

variable {M : Type*} [Category M] [Preadditive M] [HasZeroObject M] [HasShift M ℤ] [∀ n : ℤ, (shiftFunctor M n).Additive] [Pretriangulated M]

structure Cond.Near (S T : Cond M) (η : ℝ) (X Y : M) : Prop where
  below {θ} : S.below θ X → T.below (θ + η) Y
  below' {θ} : T.below θ Y → S.below (θ + η) X
  Z : ‖S.Z X - T.Z Y‖ ≤ η * S.mass X

theorem Cond.Near.mem {S : Cond M} {η : ℝ} {X Y : M} (h : S.Near S η X Y) : S.P X ↔ S.P Y :=
  ⟨fun p => (h.below ⟨p, (S.σ.exists_below _).choose_spec⟩).fst, fun p => (h.below' ⟨p, (S.σ.exists_below _).choose_spec⟩).fst⟩

namespace Lines
open RamanujanBound.Lines

variable {r : ℕ} {R : Type} [Ring R] [BigLength R]

structure NearIdentityEquivalence (r : ℕ) (S : Stable (Val R)) (η : ℝ) where
  F : (lines r).Large R ⥤ (lines r).Large R
  [commShift : F.CommShift ℤ]
  [triangulated : F.IsTriangulated]
  [equivalence : F.IsEquivalence]
  near (X a) : S.Near S.toCond η (rowAt a X) (rowAt a (F.obj X))

attribute [instance] NearIdentityEquivalence.commShift NearIdentityEquivalence.triangulated NearIdentityEquivalence.equivalence

theorem NearIdentityEquivalence.along {S : Stable (Val R)} {η : ℝ} (Φ : NearIdentityEquivalence r S η) {X} : along S univ X ↔ along S univ (Φ.F.obj X) :=
  and_congr (forall_congr' fun a => (Φ.near X a).mem) (by simp)

end Lines
end FormsAsCovers.Shear
