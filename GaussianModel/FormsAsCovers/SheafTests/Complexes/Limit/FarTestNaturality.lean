import GaussianModel.FormsAsCovers.SheafTests.Complexes.Limit.Main
import GaussianModel.FormsAsCovers.SheafTests.Complexes.Main
import GaussianModel.FormsAsCovers.SheafTests.SumOverPatches

noncomputable section
namespace FormsAsCovers.Tests
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp nine)
open Mods Filter Topology Limit Cox Space Sheaves Bound.Lift

namespace Cox
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} [NeZero r] [Module ℝ G] {P : Type} (K : Cox 𝔸 P) {n₀ : ℕ} (reg : RegularFrom 𝔸 n₀)

def toTest (D : P → ℝ) (τ : ∀ T : Sheaves P, (T.Ob → ℝ) → T.Ob → ℝ) : Test 𝔸 :=
  ⟨{K.form (K.deg D)}, ∅, fun R _ _ _ E => τ (K.sheaves reg R) (fun M => (IsomorphismClass.out M).obj.chi 0) (ob E)⟩

theorem exists_degree (ζ : Poly P) : ∃ f : G →₀ ℝ, ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (E : 𝔸.Mod R),
    (K.sheaves reg R).op ζ (fun M => (IsomorphismClass.out M).obj.chi 0) (ob E) = f.sum fun a x => x * E.obj.chi a := by
  by_cases h : ∃ (R : Type) (_ : Ring R) (_ : Algebra ℚ R), Nonempty (BigLength R)
  swap; · exact ⟨0, fun R _ _ _ => (h ⟨R, ‹_›, ‹_›, ⟨‹_›⟩⟩).elim⟩
  obtain ⟨R₀, _, _, ⟨_⟩⟩ := h
  suffices ∀ x : AddMonoidAlgebra ℝ (Submodule.span ℝ (K.nef.map K.ord : Set (P → ℝ))), ∃ f : G →₀ ℝ, ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (E : 𝔸.Mod R),
      (K.sheaves reg R).act x (fun M => (IsomorphismClass.out M).obj.chi 0) (ob E) = Finsupp.linearCombination ℝ E.obj.chi f from this (MvPolynomial.aeval (K.sheaves reg R₀).log ζ)
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, fun R _ _ _ E => congr($(map_zero (K.sheaves reg R).act) _ (ob E))⟩
  | add x y a b =>
    obtain ⟨⟨f, a⟩, g, b⟩ := And.intro a b
    exact ⟨f + g, fun R _ _ _ E => by rw [map_add _ f, ← a, ← b]; exact congrFun (LinearMap.congr_fun (map_add (K.sheaves reg R).act x y) _) _⟩
  | single u c =>
    refine ⟨.single (K.deg u) c, fun R _ _ _ E => (act_single (T := K.sheaves reg R) u).trans ?_⟩
    change c * ((ob E).twist (K.deg u)).out.obj.chi 0 = _
    rw [twist_isoClass, (𝔸.chi_additive R 0).iso (outIso _)]; simp

end Cox

variable {P Λ ι L : Type} [PseudoMetricSpace Λ] {k : ℕ} {Y : Space P} {D H : P → ℝ} {c : ℝ}

theorem exists_values : ∃ (R : Type) (_ : Ring R) (_ : Algebra ℚ R), Nonempty (BigLength R) :=
  ⟨ℚ, inferInstance, inferInstance, ⟨⟨fun _ => 0, by simp, by simp, by simp, by simp, by simp, by simp⟩⟩⟩

end FormsAsCovers.Tests
