import AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.Statement

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Gen
variable {Φ : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ]

def multiplicativeToTopHom {P : Type} [Group P] (f : Φ → P) (hf : ∀ a b, f (a * b) = f a * f b) :
    (⊤ : Subgroup Φ) →* P where
  toFun y := f y
  map_one' := by
    show f ((1 : (⊤ : Subgroup Φ)) : Φ) = 1
    rw [OneMemClass.coe_one]
    have h := hf 1 1
    rw [mul_one] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  map_mul' a b := by
    show f ((a * b : (⊤ : Subgroup Φ)) : Φ) = f a * f b
    rw [Subgroup.coe_mul]
    exact hf a b

theorem multiplicativeToTopHom_lc {P : Type} [Group P] (f : Φ → P) (hf : ∀ a b, f (a * b) = f a * f b)
    (hl : IsLocallyConstant f) : IsLocallyConstant (multiplicativeToTopHom f hf) := by
  show IsLocallyConstant (fun y : (⊤ : Subgroup Φ) => f y)
  exact hl.comp_continuous continuous_subtype_val

variable {d : ℕ} {x : Fin d → (⊤ : Subgroup Φ)}

theorem locallyConstant_hom_unique_of_freeSystem (hx : FreeSys p ⊤ d x) {P : Type} [Group P] [Finite P]
    (hP : IsPGroup p P) (f f' : Φ → P)
    (hf : ∀ a b, f (a * b) = f a * f b) (hf' : ∀ a b, f' (a * b) = f' a * f' b)
    (hl : IsLocallyConstant f) (hl' : IsLocallyConstant f') (hv : ∀ i, f (x i) = f' (x i)) :
    f = f' := by
  obtain ⟨t, _, hu⟩ := hx P hP (fun i => f (x i))
  have e1 := hu (multiplicativeToTopHom f hf) ⟨multiplicativeToTopHom_lc f hf hl, fun i => rfl⟩
  have e2 := hu (multiplicativeToTopHom f' hf') ⟨multiplicativeToTopHom_lc f' hf' hl', fun i => (hv i).symm⟩
  funext g
  exact congrArg (fun t : (⊤ : Subgroup Φ) →* P => t ⟨g, Subgroup.mem_top g⟩) (e1.trans e2.symm)

end Gen

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm
