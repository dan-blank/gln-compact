import GaussianModel.Arakelov.MatrixModules.MatrixEntries
import GaussianModel.Arakelov.GradedModules.Basic

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov
open Filter Topology Function Legs
open Maass (Scale)
open GaussianFoundations (Site)
open QuaternionForms (Gauge)
open Fintype (card)
open scoped Kronecker ENNReal

namespace Graded.Mod
variable {G A K ι κ ι' κ' : Type} [AddCommGroup G] [Ring A] [Ring K] {𝒜 : Graded G A} (T : 𝒜.Mod K) (μ : Gauge K) [Fintype ι] [Fintype ι'] [Fintype κ]
  {a b a' b' : G} {f : Matrix ι κ A}

def matrixRangeENNRank (a b : G) (f : Matrix ι κ A) : ℝ≥0∞ := μ (T.mat a b f).range ⊥

end Graded.Mod

variable {τ : Scale} {A G K Λ Λ' : Type} [CommRing A] [AddCommGroup G] [Ring K] [Fintype Λ] [Fintype Λ'] {U V W V' W' : τ → Type}
  [∀ i, Fintype (U i)] [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] [∀ i, Fintype (V' i)] [∀ i, Fintype (W' i)] {n s : ℕ} {t : ℝ}
  {C : Forms τ A G} {a b a' b' : G} {f : ∀ i, Matrix (V i) (W i) A} {f' : ∀ i, Matrix (V' i) (W' i) A}

theorem Place.maps {l} (P : Place Λ V) (Q : Place Λ W) (h : Entries (C.deg (b - a)) f) : C.graded.Maps a b (mat l P Q f) := (mat_mem P Q h · ·)

def Fits.place (h : Fits V n) : Place (Fin n) V := (Fits.nonempty (by simpa)).some
theorem Fits.prod (h : Fits V n) (k : Fits W s) : Fits (fun i => V i × W i) (n + s) := by simpa using (h.place.prod k.place).fits
theorem Fits.sum (h : Fits V n) (k : Fits W n) : Fits (fun i => V i ⊕ W i) n := by simpa using (h.place.sum k.place).fits
theorem Fits.full : Fits (fun i : τ => Fin s → Fin (τ.N i)) s := ⟨1, by simp⟩
theorem exists_fresh_legs (Λ : Type) [Countable Λ] {S : Set Site} (h : S.Countable) : ∃ l : Λ ↪ Site, ∀ j, l j ∉ S :=
  have ⟨u, i, k⟩ := Site.exists_new Λ h; ⟨⟨u, i⟩, k⟩

instance instNonemptyEmbeddingSiteOfCountable [Countable Λ] : Nonempty (Λ ↪ Site) := (exists_fresh_legs Λ Set.countable_empty).nonempty

namespace Graded.Mod
variable (T : C.graded.Mod K) (μ : Gauge K)

def rank (n : ℕ) (a b : G) (f : ∀ i, Matrix (V i) (W i) A) : ℝ≥0∞ := ⨆ (P : Place (Fin n) V) (Q) (l), T.matrixRangeENNRank μ a b (P.mat l Q f)

variable (p : Fits V n) (q : Fits W n) (h : Entries (C.deg (b - a)) f)
include p q h

end Graded.Mod
end Arakelov
