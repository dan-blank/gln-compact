import AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.HomomorphismsFromGenerators

namespace AbsoluteGrothendieck.SecondMomentModules.Mod
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section

section Aff
variable (K : Type) [CommRing K] (Q : Type) [AddCommGroup Q]

@[ext] structure groupRingAffineGroup where
  c : AddMonoidAlgebra K Q
  q : Q

variable {K Q}

instance instMulGroupRingAffineGroup : Mul (groupRingAffineGroup K Q) :=
  ⟨fun x y => ⟨x.c + AddMonoidAlgebra.single x.q 1 * y.c, x.q + y.q⟩⟩
instance instOneGroupRingAffineGroup : One (groupRingAffineGroup K Q) := ⟨⟨0, 0⟩⟩
instance instInvGroupRingAffineGroup : Inv (groupRingAffineGroup K Q) :=
  ⟨fun x => ⟨-(AddMonoidAlgebra.single (-x.q) 1 * x.c), -x.q⟩⟩

theorem r1s_mul_c (x y : groupRingAffineGroup K Q) :
    (x * y).c = x.c + AddMonoidAlgebra.single x.q 1 * y.c := rfl
theorem r1s_mul_q (x y : groupRingAffineGroup K Q) : (x * y).q = x.q + y.q := rfl
theorem r1s_one_c : (1 : groupRingAffineGroup K Q).c = 0 := rfl
theorem r1s_one_q : (1 : groupRingAffineGroup K Q).q = 0 := rfl
theorem r1s_inv_c (x : groupRingAffineGroup K Q) :
    x⁻¹.c = -(AddMonoidAlgebra.single (-x.q) 1 * x.c) := rfl
theorem r1s_inv_q (x : groupRingAffineGroup K Q) : x⁻¹.q = -x.q := rfl

theorem r1s_single_add (a b : Q) :
    (AddMonoidAlgebra.single (a + b) 1 : AddMonoidAlgebra K Q) =
      AddMonoidAlgebra.single a 1 * AddMonoidAlgebra.single b 1 := by
  rw [AddMonoidAlgebra.single_mul_single, one_mul]

theorem r1s_single_zero :
    (AddMonoidAlgebra.single (0 : Q) 1 : AddMonoidAlgebra K Q) = 1 :=
  (AddMonoidAlgebra.one_def).symm

instance instGroupGroupRingAffineGroup : Group (groupRingAffineGroup K Q) where
  mul_assoc x y z := by
    refine groupRingAffineGroup.ext ?_ ?_
    · simp only [r1s_mul_c, r1s_mul_q, r1s_single_add]
      ring
    · simp only [r1s_mul_q, add_assoc]
  one_mul x := by
    refine groupRingAffineGroup.ext ?_ ?_
    · simp only [r1s_mul_c, r1s_one_c, r1s_one_q, r1s_single_zero, one_mul, zero_add]
    · simp only [r1s_mul_q, r1s_one_q, zero_add]
  mul_one x := by
    refine groupRingAffineGroup.ext ?_ ?_
    · simp only [r1s_mul_c, r1s_one_c, mul_zero, add_zero]
    · simp only [r1s_mul_q, r1s_one_q, add_zero]
  inv_mul_cancel x := by
    refine groupRingAffineGroup.ext ?_ ?_
    · simp only [r1s_mul_c, r1s_inv_c, r1s_inv_q, r1s_one_c, neg_add_cancel]
    · simp only [r1s_mul_q, r1s_inv_q, r1s_one_q, neg_add_cancel]

def affineGroupEquivProd : groupRingAffineGroup K Q ≃ AddMonoidAlgebra K Q × Q where
  toFun x := (x.c, x.q)
  invFun y := ⟨y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFiniteGroupRingAffineGroup [Finite K] [Finite Q] : Finite (groupRingAffineGroup K Q) := by
  have : Finite (Q →₀ K) := Finite.of_equiv _ Finsupp.equivFunOnFinite.symm
  have : Finite (AddMonoidAlgebra K Q) := Finite.of_equiv _ AddMonoidAlgebra.coeffEquiv.symm
  exact Finite.of_equiv _ affineGroupEquivProd.symm

end Aff

section Grp
variable (p : ℕ) [Fact p.Prime]

instance instNeZeroPrimePowSurfaceSystem (j : ℕ) : NeZero (p ^ j) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

variable {F : Type} [Group F] [TopologicalSpace F]

theorem r1s_ext {V : Subgroup F} {g : ℕ} {a b : Fin g → V} (hS : SurfSys p V g a b)
    {P : Type} [Group P] [Finite P] (hP : IsPGroup p P) {t t' : V →* P}
    (ht : IsLocallyConstant t) (ht' : IsLocallyConstant t') (ha : ∀ i, t (a i) = t' (a i))
    (hb : ∀ i, t (b i) = t' (b i)) : t = t' := by
  have h1 := congrArg t hS.2.1
  rw [map_list_prod, List.map_ofFn, map_one] at h1
  obtain ⟨t0, -, hu⟩ := hS.2.2 P hP (fun i => t (a i)) (fun i => t (b i))
    (by simpa [Function.comp_def, map_mul, map_inv] using h1)
  rw [hu t ⟨ht, fun i => rfl, fun i => rfl⟩, hu t' ⟨ht', fun i => (ha i).symm, fun i => (hb i).symm⟩]

variable {V : Subgroup F} {h : ℕ} {π : Fin h → F → ℤ_[p]}

end Grp

end
end AbsoluteGrothendieck.SecondMomentModules.Mod
