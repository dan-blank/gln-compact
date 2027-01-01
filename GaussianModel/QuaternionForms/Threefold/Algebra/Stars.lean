import GaussianModel.QuaternionForms.Threefold.Algebra.Form
import GaussianModel.QuaternionForms.Threefold.Algebra.ProductOfCuts

noncomputable section
namespace QuaternionForms
open Walls Circles Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal Quaternion

variable {B B' B'' R R' R'' ι ι' ι'' : Type} [NRing B] [NRing R] [Fintype ι] [NRing B'] [NRing R'] [Fintype ι'] [NRing B''] [NRing R''] [Fintype ι'']

variable {y : Pt B} [y.IsAnchored]

namespace Walls.Circles
variable {J : Type} [DecidableEq J] {F : Family J y} {m : J} {η : J → (F.V m).X → ℝ} {η' : ∀ j, (F.V j).X → ℝ}

def Family.Ω (F : Family J y) (j) (f g : (F.V j).X → ℝ) : ℍ := value y (circ (F.V j) (F.c j) (F.φ j) f g)

end Walls.Circles

namespace Variety
variable {P : Variety B R' ι'}

namespace Hom.Indep
variable {Z : Variety B R ι} {Y : Variety B R'' ι''} {π : Z.Hom P} {σ : Y.Hom P} (h : π.Indep σ) (s : ∀ l, l ∈ range π.line ∨ l ∈ range σ.line)
  (b : π.base = .id B) (b' : σ.base = .id B) (e : y.comap π.base = y) (e' : y.comap σ.base = y) {c : Multiset (Form (Z.space y))}
  {c' : Multiset (Form (Y.space y))}
include h s b b'

theorem isFibreProduct {U U' U'' c'' η η'} (n : c.card + 1 = Fintype.card ι) (o : IsRegion (Z.coords y) U) (p : IsCut (Z.coords y) c U)
    (o' : IsRegion (Y.coords y) U')
    (p' : IsCut (Y.coords y) c' U') (o'' : IsRegion (P.coords y) U'') (p'' : IsCut (P.coords y) c'' U'') (a : SmoothOn (Z.coords y) η U)
    (a' : SmoothOn (Y.coords y) η' U') (k : c'' = .sq (η ∘ π.map e - η' ∘ σ.map e') ::ₘ (c.map (.comap (π.map e)) + c'.map (.comap (σ.map e'))))
    (l : π.map e ⁻¹' U ∩ σ.map e' ⁻¹' U' ⊆ U'') : (P.cut o'' p'').IsFibreProduct (Z.cut o p) (Y.cut o' p') (π.map e) (σ.map e') η η' := by
  subst k
  have k : IsPair (V := ⟨Z⟩) (W := ⟨Y⟩) (P := ⟨P⟩) ⟨π, b, e⟩ ⟨σ, b', e'⟩ := .of_cover h s
  refine ⟨π.pulls e, σ.pulls e', k.isProperMap, l, a, a', ?_, ?_, ?_⟩
  all_goals
    intro φ φ' f g t t' x w
    have α : SmoothOn (Z.coords y) η (tsupport φ) := fun x m => a x (t.2 m)
    have β : SmoothOn (Y.coords y) η' (tsupport φ') := fun x m => a' x (t'.2 m)
    replace t := tests_of_isCut_of_testOn p t
    replace t' := tests_of_isCut_of_testOn p' t'
    let u : Map (y := y) ⟨Z⟩ ⟨P⟩ := ⟨π, b, e⟩
    let u' : Map (y := y) ⟨Y⟩ ⟨P⟩ := ⟨σ, b', e'⟩
    have δ : SmoothOn (P.coords y) (η ∘ u - η' ∘ u') (tsupport (φ ∘ u * φ' ∘ u')) := fun x i => (u.left α x i).sub (u'.right β x i)
    have T := tmul δ δ (k.tests_mul_comp t t')
    have d : Fintype.card ι' = Fintype.card ι + Fintype.card ι'' := k.dim
    simp only [cut_Ω, cut_Δ]
  · exact ⟨by simp only [Ω_eq]; exact isValue.left k t t' α β n x w, Y.re_Ω (tmul β β t') ▸ k.hess t t' α β n x⟩
  all_goals by_cases n' : c'.card + 1 = Fintype.card ι''
  · exact ⟨by simp only [Ω_eq]; exact isValue.right k t t' α β n' x w, Z.re_Ω (tmul α α t) ▸ k.hess' t t' α β n' x⟩
  · rw [Y.Ω_of_card (tmul x w t') n', (Y.isInter y).card (by simpa), smul_zero, mul_zero]
    exact ⟨P.Ω_of_card (tmul (u'.right x) (u'.right w) T) (by simp; omega), (P.isInter y).card (by simp; omega)⟩
  · simp only [Ω_eq]
    exact isValue.mixed k t t' α β n n' x w
  · rw [Y.Ω_of_card (tmul β w t') n', mul_zero]
    exact P.Ω_of_card (tmul (u.left x) (u'.right w) T) (by simp; omega)

end Hom.Indep

end Variety
end QuaternionForms
