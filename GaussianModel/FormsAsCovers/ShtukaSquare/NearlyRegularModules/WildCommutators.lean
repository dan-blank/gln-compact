import GaussianModel.FormsAsCovers.HallTheorem.ThickModules.FinitePointEvaluation
import GaussianModel.FormsAsCovers.HallTheorem.Defs
import GaussianModel.Ramanujan.Field.Spaces.Functor

universe u v

noncomputable section
namespace FormsAsCovers.Blur.Letters
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Hall Hall.Pad Filter Topology
open RamanujanBound (SemiLength len rank_action rank_add_le rank_sub_le rank_comp_le_left rank_comp_le_right)

section
open Matrix
variable {K ι κ : Type} [Ring K] [Fintype ι] [DecidableEq ι] (reg : ∀ x : K, ∃ y, x * y * x = x)
include reg

theorem row_regular (e : ι → K) (s : Finset ι) : ∃ g, ∀ j ∈ s, (e ⬝ᵥ g) * e j = e j := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s _ ih =>
    obtain ⟨g, h⟩ := ih
    obtain ⟨y, w⟩ := reg ((1 - e ⬝ᵥ g) * e a)
    obtain ⟨g', k⟩ : ∃ g', e ⬝ᵥ g' = e ⬝ᵥ g + (e a - (e ⬝ᵥ g) * e a) * (y * (1 - e ⬝ᵥ g)) := by
      generalize y * (1 - e ⬝ᵥ g) = z
      exact ⟨fun i => g i + (Pi.single (M := fun _ => K) a z i - g i * e a * z), by
        simp [dotProduct, mul_add, mul_sub, sub_mul, Finset.sum_add_distrib, Pi.single_apply, Finset.sum_mul, mul_assoc]⟩
    refine ⟨g', Finset.forall_mem_insert .. |>.2 ⟨?_, fun j m => by simp [k, add_mul, mul_assoc, sub_mul (1 : K), h j m]⟩⟩
    rw [k]; linear_combination (norm := noncomm_ring) w

theorem exists_projection [Fintype κ] (E : Matrix κ ι K) : ∃ G : Matrix ι κ K, E * (1 - G * E) = 0 := by
  classical
  suffices ∀ s : Finset κ, ∃ G : Matrix ι κ K, ∀ k ∈ s, (E * (1 - G * E : Matrix ι ι K) : Matrix κ ι K) k = 0 from (this .univ).imp fun _ h => funext fun k => h k (by simp)
  intro s
  induction s using Finset.induction
  · simp
  rename_i a s _ ih
  obtain ⟨G, h⟩ := ih
  obtain ⟨g, w⟩ := row_regular reg ((E * (1 - G * E : Matrix ι ι K) : Matrix κ ι K) a) .univ
  let H : Matrix ι κ K := .of fun i k => if k = a then g i else 0
  refine ⟨G + (1 - G * E) * H * (1 - E * G), ?_⟩
  rw [show E * (1 - (G + (1 - G * E) * H * (1 - E * G)) * E) = E * (1 - G * E) - E * (1 - G * E) * H * (E * (1 - G * E)) by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one]; abel]
  generalize E * (1 - G * E) = F at h w
  have e k j : (F * H * F) k j = (F k ⬝ᵥ g) * F a j := by simp [Matrix.mul_apply, H, dotProduct]
  exact Finset.forall_mem_insert .. |>.2 ⟨by ext; simp [e, w], fun k m => by ext; simp [e, h k m]⟩

end

variable {K L J : Type} [OpField K] [OpField L] [Fintype J] {c : K →+* L} {q : Set K} {δ ε : ℝ} {s σ : L}

section
variable {C : Type u} [Category.{v} C] [Abelian C] [SemiLength C] {Y Y' : C} (ρ : L →+* End Y) (ρ' : L →+* End Y') (φ : Y ⟶ Y')

variable (c δ s) in
structure Knot where
  {ι κ : Type}
  [fintype : Fintype ι]
  [points : Fintype κ]
  (α β : ι → L)
  s₀ : κ → K
  (a b : κ → ι → K)
  small : ∃ y : L, ‖y‖ ≤ δ ∧ ∀ x : ι → K, (∀ k, ∑ i, (s₀ k * a k i - b k i) * x i = 0) → y ∣ ∑ i, (s * α i - β i) * c (x i)
  large : ∃ x : ι → K, (∀ k, ∑ i, (s₀ k * a k i - b k i) * x i = 0) ∧ 1 - δ ≤ ‖∑ i, α i * c (x i)‖

attribute [instance] Knot.fintype Knot.points

end

variable [Consts K L]

end FormsAsCovers.Blur.Letters
