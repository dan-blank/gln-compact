import GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Mixing.Basic
import GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Mixing.Smoothing
import GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Flags.PauliOrbitCentre

noncomputable section
namespace Maass.HardSubspace₂.SeparatingFlags₂.Mixing
open GaussianFoundations GaussianFoundations.Flag Lin.Sub Function MeasureTheory
open Flags (sign Action mem_of_double)
open scoped BigOperators
variable {L : Lin} [Ranked L] {α κ B : Type} [Fintype α] [Fintype κ] [Fintype B] (S : Set α) {X : L.Sub α} {x : α → L.M} (F G : GaussianFoundations.Flag (L.Sub α))

theorem map_eq {g : Mat α α} (h : Unimodular g) : h.map X = X.map g := rfl

theorem repeats_eq : repeats κ X = X.right κ := rfl

theorem isEmb {g : Mat α α} (h : Unimodular g) : (h.map (L := L)).IsEmb :=
  ⟨⟨fun _ => rk_map_eq fun _ _ e => (h _).1 (by simpa)⟩, fun _ _ => SetLike.coe_injective (Set.image_inter (h _).1)⟩

open Classical in
theorem unimodular_sign : Unimodular (.of fun x a => if a ∈ S then -x a else x a) := fun _ _ => Involutive.bijective fun x => by
  ext a; by_cases m : a ∈ S <;> simp [m]

def negate : Map (L.Sub α) (L.Sub α) := (unimodular_sign S).map

open Classical in
theorem mem_negate : x ∈ negate S X ↔ (fun a => if a ∈ S then -x a else x a) ∈ X := by
  refine Set.mem_image_iff_of_inverse (f := Mat.app _) (s := (X : Set (α → L.M))) (g := fun (x : α → L.M) a => if a ∈ S then -x a else x a) ?_ ?_ <;> intro x <;> ext a <;> by_cases m : a ∈ S <;> simp [m]

theorem displacement_eq {g : Mat (κ × α) (κ × α)} (h : Unimodular g) : displacement F h = d (F.map (repeats κ)) ((F.map (repeats κ)).map h.map) := by
  rw [displacement, Nat.card_eq_fintype_card, d]

variable (two : ∀ v : L.M, v + v = 0 → v = 0)
include two

theorem mem_of_pow {n : ℕ} (h : (2 ^ n : ℤ) • x ∈ X) : x ∈ X := by
  induction n with
  | zero => simpa using h
  | succ n ih => exact ih (mem_of_double two (by rwa [← add_smul, ← mul_two]))

theorem indicator_mem (h : x ∈ X) (k : x ∈ negate S X) : S.indicator x ∈ X := mem_of_double two <| by
  convert sub_mem h ((mem_negate S).1 k) using 1; ext a; by_cases m : a ∈ S <;> simp [m]

end Maass.HardSubspace₂.SeparatingFlags₂.Mixing
