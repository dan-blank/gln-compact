import GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.Cokernel
import GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.ApproximateSplitting

noncomputable section
namespace FormsAsCovers.Blur.Image
open GaussianFoundations.Laurent QuaternionForms Function Set
open Grand.Variety (ev od map_ev map_oddEmbedding exists_move_on)
open Gens (all)
open scoped ENNReal

variable {R R₂ ι J 𝔾 : Type} [Sections R] [OpField R₂] {s A : R} {t T c a : ℝ} {b : ι → ℝ} {P : ι → R}

theorem copy_mem (g : 𝔖) (m : s ∈ sec R a) : g • s ∈ sec R a := by
  obtain ⟨θ, k, u, -, e⟩ := CField.swaps_const g ∅ (fun _ => s) countable_empty (by simp)
  obtain ⟨θ', inv⟩ := (Const.isUnit_coe (c := .mk θ k) |>.1 u).exists_right_inv
  simpa only [e 0, mul_assoc, show θ * θ' = 1 from congrArg Const.val inv, mul_one] using mul_const_mem (const_mul_mem k m) θ'.mem

theorem move_mem (J) (m : s ∈ sec R a) : move J s ∈ sec R a := let ⟨g, e⟩ := exists_move_eq J s; e ▸ copy_mem g m

section
variable (Y : Space R) {X : ℝ → Submodule Y.Λ Y.Amb} {𝔯 : Set (ℝ × R)}

theorem relations_le (mem : ∀ l, P l ∈ sec R (b l)) (T) : relations Y.Γ b P T ≤ Y.Γ T := iSup_le fun l => (Y.im_le (move_mem _ (mem l)) _).trans (by simp)

theorem len_move [Countable ι] (J) (s : ι → R) (t : ι → ℝ) : Y.G (⨆ k, Y.im (move J (s k)) (t k)) ⊥ = Y.G (⨆ k, Y.im (s k) (t k)) ⊥ := by
  obtain ⟨g, e⟩ := exists_move_on J (countable_range s)
  simpa only [forall_mem_range.1 e] using len_copy Y g s t

def cokernel (mem : ∀ l, P l ∈ sec R (b l)) : Y.Quotient :=
  let Z : ℝ → Submodule Y.Λ Y.Amb := relations Y.Γ b P
  have stable {a t s} {ξ : Y.Amb} (m : s ∈ sec R a) : ξ ∈ Z t → ev s • ξ ∈ Z (a + t) := relations_smul (Y.smul_mem (move_mem _ m))
  { toSpace := { Y with
      left := .compHom _ ev
      comm := letI := Y.left; @SMulCommClass.mk R Y.Λ Y.Amb ⟨fun s ξ => ev s • ξ⟩ _ fun s => Y.comm.smul_comm (ev s)
      smul_mem := fun m => Y.smul_mem (move_mem _ m) }
    mult := 1
    len_eq _ _ := (congrArg ENNReal.toReal (len_move Y ..)).trans (one_mul _).symm
    Z, le := relations_le Y mem, stable }

def ideal₁ (X : ℝ → Submodule Y.Λ Y.Amb) (𝔯 : Set (ℝ × R)) (T : ℝ) : Submodule Y.Λ Y.Amb := ⨆ p ∈ 𝔯, Y.times p.2 (X (T - p.1))

end

variable [Group 𝔾] [MulSemiringAction 𝔾 R] {𝒮 : ℝ × ℝ → AddSubgroup R₂} {B : Space₂ 𝒮} {Y : Space R} {x : R →ₒ R₂} {𝓓 : Set ℝ} {𝓢 𝔞 𝔟 𝔠 : Gens R₂}
  {Φ : ℝ × ℝ → R₂ → R} {γ : 𝔾 → R₂ ≃+* R₂}

variable (B Y x γ) in
structure Translates : Prop where
  sym : Y.Symmetric 𝔾
  strong : Y.Strong 𝔾
  respects (g : 𝔾) : B.Respects ⊥ (γ g)
  copy (g : 𝔾) (h : 𝔖) (f : R₂) : γ g (h • f) = h • γ g f
  snd (g : 𝔾) (s : R) : γ g (x s) = x (g • s)

def push (Φ : ℝ × ℝ → R₂ → R) (𝔞 : Gens R₂) : Set (ℝ × R) := (fun p => (p.1.2, Φ p.1 p.2)) '' 𝔞

namespace IsImage
variable (i : IsImage B Y x t c 𝓓 𝓢 Φ) (mT : T ∈ 𝓓) [Finite ι] (mb : ∀ l, b l ∈ 𝓓) (mem : ∀ l, P l ∈ sec R (b l))
include i mT mb mem

theorem single {D : ι → ℝ × ℝ} {f : ι → R₂} (m : ∀ k, (D k, f k) ∈ 𝓢) :
    B.G (⨆ k, (B.Γ ((t, T) - (D k + (0, b k)))).map (DistribSMul.toLinearMap B.Λ B.Amb (ev (f k) * od (x (P k))))) ⊥ =
      .ofReal c * Y.G (⨆ k, Y.im (ev (Φ (D k) (f k)) * od (P k)) (T - ((D k).2 + b k))) ⊥ := by
  have := i.len (Ω := Unit) (f := fun k _ => f k) mT mb (fun k _ => m k) mem
  rw [← B.G.map_eq (f := .proj ()) (Equiv.funUnique ..).injective, ← Y.G.map_eq (f := .proj ()) (Equiv.funUnique ..).injective] at this
  simp only [Submodule.map_bot, Submodule.map_iSup, ← Submodule.map_comp, sub_sub] at this
  simp only [Prod.sub_def, Prod.fst_add, Prod.snd_add, add_zero]; exact this

variable (h : HasImage B Y x)
include h

theorem snd (one : (0, 1) ∈ 𝓢) : B.G (⨆ k, (B.Γ ((t, T) - (0, b k))).map (DistribSMul.toLinearMap B.Λ B.Amb (x (P k)))) ⊥ =
    .ofReal (c * ‖Φ 0 1‖) * Y.G (⨆ k, Y.im (P k) (T - b k)) ⊥ := by
  have := i.single mT mb mem fun _ => one
  simp only [map_one, _root_.one_mul, zero_add, Prod.snd_zero, Space.im, Y.times_mul, ← Y.times_iSup] at this
  rw [← (B.keeps_move h.algebra GaussianFoundations.TestsBoundedBy.odd).iSup _ fun k => h.snd_mem (mem k), ENNReal.ofReal_mul' (norm_nonneg _), mul_assoc, ← len_move Y GaussianFoundations.TestsBoundedBy.odd]
  let M := cokernel Y mem
  let Z : Space R := { M.toSpace with Γ := M.Z, smul_mem := M.stable, finite := fun t => M.ne_top (M.le t) }
  refine this.trans (congrArg _ ((ENNReal.ofReal_toReal (Z.ne_top (Z.im_le (const_mem i.const) T))).symm.trans ?_))
  change ENNReal.ofReal (Z.len (Z.im _ T)) = _
  rw [Z.len_const i.const, ENNReal.ofReal_mul (norm_nonneg _), Space.len, ENNReal.ofReal_toReal (Z.finite T)]; rfl

variable (k : Translates B Y x γ) (zero : 0 ∈ 𝓓) (sub : 𝓢 ⊆ all 𝒮)
include k zero sub

end IsImage
end FormsAsCovers.Blur.Image
