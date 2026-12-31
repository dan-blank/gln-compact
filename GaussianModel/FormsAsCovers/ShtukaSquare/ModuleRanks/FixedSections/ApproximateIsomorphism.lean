import GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.Defs
import GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Modules

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Submodule
open Grand.Variety (ev od)
open scoped ENNReal NNReal
variable {R Λ : Type} [Sections R] [Ring Λ] {G : Gauge Λ} {δ δ' : ℝ≥0∞}

namespace Fixed
section
variable {V V' : Type} [AddCommGroup V] [Module Λ V] [AddCommGroup V'] [Module Λ V'] (G) {X Y X' Y' : Submodule Λ V}

theorem le_of_inf (h : X ≤ X') (k : ∀ ξ ∈ X, ξ ∈ Y' → ξ ∈ Y) : G X Y ≤ G X' Y' :=
  (G.anti_right (Y' := X ⊓ Y') fun ξ m => k ξ m.1 m.2).trans ((G.self_inf ..).trans_le (G.mono_left h))

theorem through (X Y Z : Submodule Λ V) : G X Z ≤ G X Y + G (X ⊓ Y) Z := G.self_inf X Y ▸ G.triangle ..

theorem le_of_sup (h : X ≤ X' ⊔ Y) : G X Y ≤ G X' Y := (G.mono_left h).trans_eq (G.sup_self ..)

theorem kernel_le (f : V →ₗ[Λ] V') {X A L : Submodule Λ V} {X' A' L' B' : Submodule Λ V'} (a : A ≤ X) (x : X ≤ X'.comap f) (l : L ≤ L'.comap f) :
    G (X ⊓ L'.comap f) (A ⊓ B'.comap f ⊔ L) ≤ G X (A ⊔ L) + (G (A.map f) A' + G (A' ⊓ X' ⊓ L') B') := by
  refine (G.triangle _ (A ⊓ L'.comap f ⊔ L) _).trans (add_le_add (le_of_inf G inf_le_left fun ξ m k => ?_) ((G.sup_sup ..).trans ?_))
  · obtain ⟨u, i, v, j, rfl⟩ := mem_sup.1 k
    exact add_mem_sup ⟨i, (Submodule.add_mem_iff_left _ (l j)).1 m.2⟩ j
  rw [G.self, add_zero]
  refine (le_of_inf G le_rfl (Y := A ⊓ B'.comap f) (X := A ⊓ L'.comap f) (Y' := B'.comap f) fun ξ m k => ⟨m.1, k⟩).trans ?_
  rw [← G.map_left]
  refine (through G _ A' _).trans (add_le_add (G.mono_left (map_mono inf_le_left)) (G.mono_left ?_))
  rintro _ ⟨⟨ξ, m, rfl⟩, k⟩; exact ⟨⟨k, x (a m.1)⟩, m.2⟩

end

variable (U : SubquotientModule₂ ℚ R Λ) (𝓡 : Graded ℚ R) (L Rel : ℚ → Submodule Λ U.V)

variable (G) in
structure Holds (δ : ℝ≥0∞) (a b : ℚ) (s : R) : Prop where
  defect : G ((Rel a ⊓ U.part a).map (U.act a b s)) (Rel b) ≤ δ
  total : G (U.part a) (Rel a ⊓ U.part a ⊔ L a) ≤ δ
  single : G (Rel b ⊓ U.part b ⊓ L b) (U.bot b) ≤ δ

variable {U 𝓡 L Rel} {a b T : ℚ} {s s' : R}

end Fixed

end FormsAsCovers.Blur.ModuleRanks
