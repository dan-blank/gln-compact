import ArtinConjecture.AllFieldsProofs.RankInduction.LocalPresentation.Basic
import ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.FirstOrderGroup

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.LocalCocycleObstruction
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFieldsProofs.ErasingSubstitution
open scoped Classical

variable {n : ℕ} {R R' : Type} [CommRing R] [CommRing R']

def tw (i : Fin (n + 1)) : Fin (n + 1) := sh (n := n) (n / 2 + 1) i

theorem tw_tw (h : Odd n) (i : Fin (n + 1)) : tw (tw i) = i := sh_sh h i

theorem tw_lo (h : Odd n) {i : Fin (n + 1)} (l : i.1 ≤ n / 2) : (tw i).1 = n / 2 + 1 + i.1 := by
  obtain ⟨m, rfl⟩ := h
  simp only [tw, sh, Fin.val_ofNat]; exact Nat.mod_eq_of_lt (by omega)

theorem tw_hi (h : Odd n) {i : Fin (n + 1)} (l : ¬ i.1 ≤ n / 2) : (tw i).1 + (n / 2 + 1) = i.1 := by
  have e := tw_tw h i
  have : (tw i).1 ≤ n / 2 := by
    obtain ⟨m, rfl⟩ := h
    simp only [tw, sh, Fin.val_ofNat]
    have := i.2
    rw [show (2 * m + 1) / 2 + 1 + i.1 = (i.1 - (m + 1)) + (2 * m + 1 + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  have := tw_lo h this
  rw [e] at this; omega

variable (s : Bool) (C : Set ℕ) (T : Prop) (Z : Set ℕ)

structure IsAllowedMatrix (y : Mat n R) : Prop where
  tri : y ∈ tri n R s
  cut : ∀ i k : Fin (n + 1), Across C i k → y i k = 0
  half : T → ∀ i k : Fin (n + 1), Across {n / 2} i k → y i k = 0
  tie : T → ∀ i k : Fin (n + 1), y (tw i) (tw k) = y i k

variable {s C T Z} {x y a : Mat n R}

theorem IsAllowedMatrix.zero : IsAllowedMatrix s C T (0 : Mat n R) := ⟨zero_mem _, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
theorem IsAllowedMatrix.map (hy : IsAllowedMatrix s C T y) (f : R →+* R') : IsAllowedMatrix s C T (y.map f) :=
  ⟨fun i k o => by simp [hy.tri i k o], fun i k h => by simp [hy.cut i k h], fun t i k h => by simp [hy.half t i k h],
    fun t i k => by simp [hy.tie t]⟩
theorem swap_invariant_iff_halves_eq (o : Odd n) (half : ∀ i k : Fin (n + 1), Across {n / 2} i k → y i k = 0) :
    (∀ i k : Fin (n + 1), y (tw i) (tw k) = y i k) ↔
      ∀ i k : Fin (n / 2 + 1), y (sh 0 i) (sh 0 k) = y (sh (n / 2 + 1) i) (sh (n / 2 + 1) k) := by
  have s0 (j : Fin (n / 2 + 1)) : (sh 0 j : Fin (n + 1)).1 = j.1 := by
    simp only [sh, Fin.val_ofNat, zero_add]; exact Nat.mod_eq_of_lt (by omega)
  have s1 (j : Fin (n / 2 + 1)) : (sh (n / 2 + 1) j : Fin (n + 1)) = tw (sh 0 j) := by
    ext; simp only [tw]; simp only [sh, Fin.val_ofNat, zero_add, Nat.add_mod_mod]
  simp only [s1]
  refine ⟨fun h i k => (h _ _).symm, fun h => ?_⟩
  have lo (i k : Fin (n + 1)) (a : i.1 ≤ n / 2) (b : k.1 ≤ n / 2) : y (tw i) (tw k) = y i k := by
    have := h ⟨i, by omega⟩ ⟨k, by omega⟩
    rw [show (sh 0 (⟨i, by omega⟩ : Fin (n / 2 + 1)) : Fin (n + 1)) = i from Fin.ext (s0 _),
      show (sh 0 (⟨k, by omega⟩ : Fin (n / 2 + 1)) : Fin (n + 1)) = k from Fin.ext (s0 _)] at this
    exact this.symm
  intro i k
  have := i.2
  have := k.2
  have ⟨m, hm⟩ := o
  by_cases a : i.1 ≤ n / 2 <;> by_cases b : k.1 ≤ n / 2
  · exact lo i k a b
  · have := tw_lo o a; have := tw_hi o b
    rw [half i k (across_singleton.2 (by omega)), half _ _ (across_singleton.2 (by omega))]
  · have := tw_hi o a; have := tw_lo o b
    rw [half i k (across_singleton.2 (by omega)), half _ _ (across_singleton.2 (by omega))]
  · have := tw_hi o a; have := tw_hi o b
    rw [← lo (tw i) (tw k) (by omega) (by omega), tw_tw o, tw_tw o]

end ArtinAllFieldsProofs.LocalCocycleObstruction
