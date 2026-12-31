import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part03.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part03.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.G
open IntermediateField Module Filter ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
section
variable {l : ℕ} [Fact l.Prime] {O : Type} [Group O] [TopologicalSpace O] (S : Set O)
def up : H1 l S →ₗ[ℚ_[l]] Submodule.span ℂ_[l] (AbsoluteGenusZero.PadicComplexHoms l S) where
  toFun v := ⟨_, j1_up v.2 1⟩
  map_add' _ _ := Subtype.ext (funext fun _ => add_smul ..)
  map_smul' _ _ := Subtype.ext (funext fun _ => mul_smul ..)
def dn (f : ℂ_[l] →ₗ[ℚ_[l]] ℚ_[l]) : Submodule.span ℂ_[l] (AbsoluteGenusZero.PadicComplexHoms l S) →ₗ[ℚ_[l]] O → ℚ_[l] := f.compLeft O ∘ₗ (Submodule.subtype _).restrictScalars _
theorem contraction_smul_base_change (f c) (v : H1 l S) : dn S f (c • up S v) = f c • v.1 := funext fun u => show f (c * v.1 u • 1) = _ by simp [mul_comm]
end
variable {k K Ω F : Type} [Field k] [Field K] [Algebra k K] [Field Ω] [Field F] [Algebra Ω F] {r : ℕ} {C₀ : Fin r → IntermediateField k K} {C : Fin r → IntermediateField Ω F} (R : ∀ i, Ge (C i) →* Ge (C₀ i)) {l : ℕ} [Fact l.Prime]
variable [IsAlgClosed Ω] [IsAlgClosed F] [CharZero Ω] (cv : ∀ i, Cv (C i) ∅) {J : K →+* F} (h : ∀ i u z, J ((R i u).1 z) = u.1 (J z))
variable (rb : CompleteCurveMapsFreeValues) (m : Nonempty (Ω →+* Qb l)) (bj : ∀ i, Set.BijOn (· ∘ R i) (AbsoluteGenusZero.PadicComplexHoms l (MaxProPUnramifiedKernel (C₀ i) ∅ l : Set (Ge (C₀ i)))) (AbsoluteGenusZero.PadicComplexHoms l (MaxProPUnramifiedKernel (C i) ∅ l : Set (Ge (C i)))))
include cv rb m bj
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.G
