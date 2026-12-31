import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.Converse

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable {p : ℕ} [Fact p.Prime]


theorem as_restr {G M Ω : Type} [Group G] [Field M] [Field Ω] [Algebra M Ω] (s : G →* RingAut Ω)
    (h : ∀ (σ : G) (z : M), ∃ z' : M, s σ (algebraMap M Ω z) = algebraMap M Ω z') :
    ∃ a : G →* RingAut M, ∀ (σ : G) (z : M), s σ (algebraMap M Ω z) = algebraMap M Ω (a σ z) := by
  choose a0 ha0 using h
  have hi := (algebraMap M Ω).injective
  have hm : ∀ (σ τ : G) (z : M), a0 (σ * τ) z = a0 σ (a0 τ z) := fun σ τ z => hi (by
    rw [← ha0, ← ha0, ← ha0, map_mul]
    rfl)
  have h1 : ∀ z : M, a0 1 z = z := fun z => hi (by
    rw [← ha0, map_one]
    rfl)
  let A : G → RingAut M := fun σ =>
    { toFun := a0 σ
      invFun := a0 σ⁻¹
      left_inv := fun z => by rw [← hm, inv_mul_cancel, h1]
      right_inv := fun z => by rw [← hm, mul_inv_cancel, h1]
      map_mul' := fun z w => hi (by rw [← ha0, map_mul, map_mul, map_mul, ha0, ha0])
      map_add' := fun z w => hi (by rw [← ha0, map_add, map_add, map_add, ha0, ha0]) }
  exact ⟨MonoidHom.mk' A fun σ τ => RingEquiv.ext (hm σ τ), ha0⟩

end
end AbsoluteGrothendieck.CurveSurfaceGroup
