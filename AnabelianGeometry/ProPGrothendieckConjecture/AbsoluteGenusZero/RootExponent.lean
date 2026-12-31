import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CuspCoordinates.CuspidalDivisorRoots

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open ProPGrothendieck.SurfaceActionLimitTower IntermediateField PadicInt
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] {k F : Type} [Field k] [Field F] [Algebra k F] {M : IntermediateField k F}
  {h : Ge M →* P} {O : Subgroup P} {Z : ℕ → F} {f g : F} {s s' : Ge M} {t u : ℤ_[p]}
variable (Z f s t) in
def RootExponentRelation : Prop := ∀ n y, y ^ p ^ n = f → Z n ^ (toZModPow n t).val * s.1 y = y
theorem a2_fix (s : Ge M) {n : ℕ} {z : F} (e : z ^ p ^ n = 1) : s.1 z = z := (hs_mem _).1 s.2 _ (.of_pow (NeZero.pos _) (e ▸ isAlgebraic_one))
theorem a2_ne {n : ℕ} {y : F} (f0 : f ≠ 0) (e : y ^ p ^ n = f) : y ≠ 0 := fun z => f0 (by simp [← e, z, NeZero.ne p])
variable [CharZero F] [IsAlgClosed F] (z : MarkedLine.IsCompatiblePrimitiveRootSystem₄ p Z)
include z
theorem RootExponentRelation.comp (a : RootExponentRelation Z f s t) (b : RootExponentRelation Z f s' u) : RootExponentRelation Z f (s * s') (t + u) := fun n y e => by
  have := congrArg s.1 (b n y e)
  rw [map_mul, map_pow, a2_fix s (z n).1.1] at this
  rw [(((MarkedLine.rootsOfUnity_holds p F).2 Z z).2.1 ..).1, mul_assoc, Subgroup.coe_mul, AlgEquiv.mul_apply, this, a n y e]
theorem RootExponentRelation.mul (f0 : f ≠ 0) (a : RootExponentRelation Z f s t) (b : RootExponentRelation Z g s u) : RootExponentRelation Z (f * g) s (t + u) := fun n y e => by
  obtain ⟨w, o⟩ := IsAlgClosed.exists_pow_nat_eq f (NeZero.pos (p ^ n))
  obtain ⟨y, rfl⟩ : ∃ x, y = w * x := ⟨y / w, (mul_div_cancel₀ _ (a2_ne f0 o)).symm⟩
  rw [mul_pow, o] at e
  rw [(((MarkedLine.rootsOfUnity_holds p F).2 Z z).2.1 ..).1, map_mul, mul_mul_mul_comm, a n w o, b n y (mul_left_cancel₀ f0 e)]
variable [CharZero k] [IsAlgClosed k] [T2Space P] {r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {C : Set (ValuationSubring M)} {x : F} {v : Cusp₂ S → k} (mc : IsHyperbolicCurveProGroup p {p} (CuspidalInertiaGroups S) M C h) (G : IsGenusZeroSubgroup S O) (L : LayerProperties S O)
  (ch : IsLayerCoordinate h O x v) (sp : ∀ a b, v a = v b → SameCuspClass O a b) (a0 : ∀ (U : Subgroup (Ge M)) e, IsOpen (U : Set (Ge M)) → (U.subgroupOf (O.comap h)).Normal → U.relIndex (O.comap h) = p ^ e →
      (∀ V, IsPlaceTrivialOnConstants k V → InertiaImage h V = {1} → ∀ s : Ge M, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → s ∈ U) → h.ker ≤ U)
include mc G L ch sp a0
end
end ProPGrothendieck.AbsoluteGenusZero
