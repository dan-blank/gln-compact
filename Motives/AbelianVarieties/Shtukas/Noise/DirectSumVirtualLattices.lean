import Motives.AbelianVarieties.Shtukas.Noise.IntegralMaps
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false

noncomputable section
namespace ShtukaTheory
open Filter Function Index

variable {R M M' M'' ι : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup M''] [Module R M''] [Fintype ι]

open Spaces

namespace Fibre
variable [StateTheory] [ElementFunctorNoiseTheory] {I : Index} {S : I → System} {φ : Fibre I S}
  [Module.Free R M] [Module.Finite R M] [Module.Free R M'] [Module.Finite R M'] [Module.Free R M''] [Module.Finite R M'']
  {Y Z : ∀ i, (S i).Boxes R M} {Y' Z' : ∀ i, (S i).Boxes R M'} {Y'' : ∀ i, (S i).Boxes R M''} {n t : I → ℕ} {τ a : ℝ}

section
variable {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y Z : ∀ i, (S i).Flag (X i)}

theorem State.N_along [∀ i, Finite (X' i)] {j : ∀ i, X i →+ X' i} (h : φ.State Y) (hX : I.Sample X')
    (hj : ∀ᶠ i in I.𝒰, ∃ r : X' i →+ X i, ∀ x, r (j i x) = x) :
    φ.N (fun i => (S i).along (j i) (Y i)) = (φ.N Y).map (φ.hom j) := by
  have k := h.along hX hj
  obtain ⟨r, hr⟩ := I.skolem hj
  refine le_antisymm (fun x hx => ⟨φ.hom r x, ?_, ?_⟩) (AddSubgroup.map_le_iff_le_comap.2 ((h.mor_iff k).1 (h.mor_along hX hj)))
  · exact (k.mor_iff h).1 (h.along_mor hX hj h (h.self.of_eq (hr.mono fun _ e => (AddMonoidHom.ext e).symm))) x hx
  have z := k.smul le_rfl
  have := h.finite
  have := (k.mor_iff z).1 (h.along_mor (f := fun i => (j i).comp (r i) - .id _) hX hj z
    (Mor.zero.of_eq (hr.mono fun _ e => by ext; simp [e]))) x hx
  rwa [z.def_N.eq_bot (by rw [z.dim_N, k.rk_smul le_rfl, zero_mul]), hom_sub, hom_id, ← hom_hom, AddSubgroup.mem_bot,
    sub_eq_zero] at this

end

end Fibre
end ShtukaTheory
