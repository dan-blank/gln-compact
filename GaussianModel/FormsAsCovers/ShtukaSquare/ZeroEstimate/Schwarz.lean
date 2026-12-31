import GaussianModel.FormsAsCovers.ShtukaSquare.ZeroEstimate.GaussPointDivisors

noncomputable section
namespace FormsAsCovers.Blur.Zero
open Finset Fintype QuaternionForms Matrix
open scoped BigOperators

variable {k E R ι P : Type} [Field k] [VField E] [Algebra k E] [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype P]

def IsSimple (M : ℕ) (a : P → ι → R) : Prop := ∃ t : P → ι → (ι → R) × R, t.Injective ∧ (∀ i, (Set.range (t · i)).ncard ≤ M) ∧
  ∀ p, IsUnit (Matrix.of fun i => (t p i).1) ∧ ∀ i, (t p i).1 ⬝ᵥ a p + (t p i).2 = 0 ∧ ∀ q, t q i ≠ t p i → IsUnit ((t q i).1 ⬝ᵥ a p + (t q i).2)

theorem isSimple_box {F : Type} [Field F] {a : P → ι → F} {M} (inj : a.Injective) (h : ∀ i, (Set.range (a · i)).ncard ≤ M) : IsSimple M a := by
  refine ⟨fun p i => (Pi.single i 1, -a p i), fun p q e => inj (funext fun i => by simpa using congrFun e i), fun i => le_trans ?_ (h i),
    fun p => ⟨?_, fun i => ⟨by simp, fun q n => ?_⟩⟩⟩
  · rw [Set.range_comp' (fun x => (Pi.single i 1, -x)) (a · i)]
    exact Set.ncard_image_le
  · convert isUnit_one (M := Matrix ι ι F)
    ext i j; simp [one_apply, Pi.single_apply, eq_comm]
  · simpa [add_neg_eq_zero, eq_comm] using n.symm

variable [Roomy k E] [Nonempty ι] {f : (ι → k) → E} {D M : ℕ} {a : P → ι → R} {φ : R →+* k} {ϖ : k} {θ η : ℝ}

local notation "m" => Fintype.card ι

end FormsAsCovers.Blur.Zero
