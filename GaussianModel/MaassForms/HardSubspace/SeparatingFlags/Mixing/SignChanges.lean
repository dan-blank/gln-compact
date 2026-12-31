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

theorem reflects : Reflects (negate (L := L) S) := ⟨isEmb _, fun X => by ext; simp only [mem_negate]; congr! 2; split_ifs <;> simp⟩

theorem displacement_eq {g : Mat (κ × α) (κ × α)} (h : Unimodular g) : displacement F h = d (F.map (repeats κ)) ((F.map (repeats κ)).map h.map) := by
  rw [displacement, Nat.card_eq_fintype_card, d]

def odd (c : α → B → Bool) (u : B → Bool) : Set α := {a | sign (c a) u = -1}

theorem mem_negate_odd {c : α → B → Bool} {u} : x ∈ negate (odd c u) X ↔ (fun a => sign (c a) u • x a) ∈ X := by
  rw [mem_negate]; congr! 2 with a
  obtain e | e := mul_self_eq_one_iff.1 (Flags.sign_mul_self (c a) u) <;> simp [odd, e]

def parities (c : α → B → Bool) : Action (Multiplicative (B → Bool)) (L.Sub α) :=
  ⟨fun u => negate (odd c u.toAdd), fun _ => isEmb _, fun _ => by ext; simp [mem_negate_odd],
    fun _ _ _ => by ext; simp only [mem_negate_odd, toAdd_mul, Flags.sign_add, smul_smul, Int.mul_comm]⟩

variable (two : ∀ v : L.M, v + v = 0 → v = 0)
include two

theorem mem_of_pow {n : ℕ} (h : (2 ^ n : ℤ) • x ∈ X) : x ∈ X := by
  induction n with
  | zero => simpa using h
  | succ n ih => exact ih (mem_of_double two (by rwa [← add_smul, ← mul_two]))

theorem indicator_mem (h : x ∈ X) (k : x ∈ negate S X) : S.indicator x ∈ X := mem_of_double two <| by
  convert sub_mem h ((mem_negate S).1 k) using 1; ext a; by_cases m : a ∈ S <;> simp [m]

theorem exists_split [Complete L] [DecidableEq B] (c : α → B → Bool) :
    ∃ G : GaussianFoundations.Flag (L.Sub α), (∀ T, G.map (negate (c ⁻¹' T)) = G) ∧ d F G ^ 2 ≤ 𝔼 u, d F (F.map (negate (odd c u))) ^ 2 := by
  classical
  refine ⟨(parities c).centre F, fun T => GaussianFoundations.Flag.ext fun t => ?_, ?_⟩
  · refine (eq_of_le_of_rk_le (α := L.Sub α) (fun x m => ?_) ((reflects _).rk_eq _).le).symm
    have k (u) := mem_negate_odd.1 (((parities c).centre_fixed F t (.ofAdd u)).ge m)
    refine (mem_negate _).2 (mem_of_pow two (n := Fintype.card B) ?_)
    convert sum_mem fun b (_ : b ∈ Finset.univ) => zsmul_mem (sum_mem fun u (_ : u ∈ Finset.univ) => zsmul_mem (k u) (sign u b)) (if b ∈ T then -1 else 1)
    ext a; simp only [Finset.sum_apply, Pi.smul_apply, toAdd_ofAdd, smul_smul, ← Finset.sum_smul, Flags.sign_comm (c a), Flags.sum_sign]
    by_cases m : c a ∈ T <;> simp [m]
  · simp only [d_sq, ← Finset.expect_div]; gcongr ?_ / _
    exact (le_mul_of_one_le_left (sq_nonneg _) one_le_two).trans
      (((parities c).delta_sq_le F).trans_eq (Fintype.expect_equiv Multiplicative.toAdd _ _ fun _ => rfl))

end Maass.HardSubspace₂.SeparatingFlags₂.Mixing
