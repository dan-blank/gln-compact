import GaussianModel.FormsAsCovers.ShtukaSquare.StableIdeals.SubsequenceDiagonals
import GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.Cokernel
import GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.Main
import GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.MatrixUpperBound

noncomputable section
namespace FormsAsCovers.Blur.Steady
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Image
open Grand.Variety (late ev od commute_evenEmbedding_oddEmbedding)
open FormsAsCovers.Blur.True (termwise)
open scoped ENNReal

variable {F ι κ : Type} [OpField F]

local notation "R" => UltraPower F late

def rationalBidegrees : AddSubgroup (ℝ × ℝ) := ((Rat.castHom ℝ).prodMap (Rat.castHom ℝ)).toAddMonoidHom.range

variable {𝒮 : ℝ × ℝ → AddSubgroup (UltraPower F late)} (B : Space₂ 𝒮) {D : ℝ × ℝ} {𝔞 𝔟 𝔠 : Gens (UltraPower F late)}

def row (p : κ → (ℝ × ℝ) × R) (D : ℝ × ℝ) : Submodule B.Λ B.Amb := ⨆ k, (B.Γ (D - (p k).1)).map (DistribSMul.toLinearMap B.Λ B.Amb (p k).2)

def len (p : κ → (ℝ × ℝ) × R) (D : ℝ × ℝ) : ℝ := (B.G (row B p D) ⊥).toReal

structure HasJumps : Prop where
  mem {D : ℝ × ℝ} {x : ℕ → R} : D ∈ rationalBidegrees → (∀ m, x m ∈ 𝒮 D) → ∀ᶠ j in fast, jump j x ∈ 𝒮 D
  tendsto {κ : Type} [Fintype κ] {a : κ → ℝ × ℝ} {x : κ → ℕ → R} {D : ℝ × ℝ} : D ∈ rationalBidegrees → (∀ k, a k ∈ rationalBidegrees) → (∀ k m, x k m ∈ 𝒮 (a k)) →
    ∀ᶠ j in fast, Tendsto (fun m => len B (fun k => (a k, x k m)) D) late (𝓝 (len B (fun k => (a k, jump j (x k))) D))

theorem hasJumps {K : Type} [OpField K] [Grand.Variety.Consts K F] {d : ℕ} [NeZero d] (X : True.Tower K F late (Fin 2) d) : HasJumps X.space₂ := by
  have eq (q : ℚ × ℚ) : True.real ![q.1, q.2] = ![(q.1 : ℝ), q.2] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  refine ⟨?_, ?_⟩
  · rintro _ x ⟨q, rfl⟩ h
    have := @jump_mem _ _ _ _ _ _ _ _ _ X ![q.1, q.2] _ x
    rw [eq] at this; exact this h
  · rintro κ _ a x _ ⟨q, rfl⟩ r h
    choose b e using r
    obtain rfl : (fun k => (((b k).1 : ℝ), ((b k).2 : ℝ))) = a := funext e
    have := tendsto_jump X (a := ![q.1, q.2]) (x := x) (t := fun k => ![(q - b k).1, (q - b k).2]) fun k m => by
      rw [show ![q.1, q.2] - ![(q - b k).1, (q - b k).2] = ![(b k).1, (b k).2] by simp, eq]; exact h k m
    simp only [eq] at this
    simp only [Prod.fst_sub, Prod.snd_sub, Rat.cast_sub] at this
    exact this

variable {B} {p : κ → (ℝ × ℝ) × UltraPower F late} {γ : UltraPower F late →+* UltraPower F late}

variable [Fintype ι] {b : ι → ℝ × ℝ} {P : ι → UltraPower F late}

variable (h : IsAlgebra 𝒮) (mem : ∀ l, P l ∈ 𝒮 (b l))
include h mem

variable (jumps : HasJumps B) {g : ℕ → F →ₒ F} (keeps : ∀ m, B.Keeps (UltraPower.map late (g m)).toRingHom) (keeps' : B.Keeps (termwise g).toRingHom)
  (rat : D ∈ rationalBidegrees) (rat' : ∀ l, b l ∈ rationalBidegrees)
include jumps keeps keeps' rat rat'

end FormsAsCovers.Blur.Steady
