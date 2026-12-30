import AbcConjecture.NumberFields.RelativeDiscriminant.Descent

noncomputable section
namespace AbcNumberFields.Relative.SystemOfState
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.Four
open AbcNumberFields.V.EffSharp.Adjunction (subst)

variable {k : Type} [Field k] {d N : ℕ} (𝓛 : Locus (Fin d) 0) (a : Fin d → k) (ξ : Fin N → MvPolynomial (Fin d) ℤ)

abbrev NotFree : Type := {l : Fin d // l ∉ Finset.univ.map 𝓛.e}

abbrev NonzeroIndex : Type := {i : Fin N // aeval a (ξ i) ≠ 0}

instance : Fintype (NonzeroIndex a ξ) := Fintype.ofFinite _

abbrev Extra : Type := NotFree 𝓛 ⊕ (Unit ⊕ NonzeroIndex a ξ)

abbrev rank : ℕ := Fintype.card (Extra 𝓛 a ξ)

def enum : Fin (rank 𝓛 a ξ) ≃ Extra 𝓛 a ξ := (Fintype.equivFin _).symm

abbrev Coords : Type := Fin 𝓛.s ⊕ Fin (rank 𝓛 a ξ)

variable {𝓛} in
def freeIndex {l : Fin d} (h : l ∈ Finset.univ.map 𝓛.e) : Fin 𝓛.s := (Finset.mem_map.1 h).choose

def shift (l : Fin d) : ℤ := by
  classical
  exact if a l = 0 then 1 else 0

def dependentVar (δ : Extra 𝓛 a ξ) : MvPolynomial (Coords 𝓛 a ξ) ℤ := X (.inr ((enum 𝓛 a ξ).symm δ))

def coord (l : Fin d) : MvPolynomial (Coords 𝓛 a ξ) ℤ :=
  if h : l ∈ Finset.univ.map 𝓛.e then X (.inl (freeIndex h)) else dependentVar 𝓛 a ξ (.inl ⟨l, h⟩) - C (shift a l)

def lift (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) : MvPolynomial (𝓛.γ ⊕ Coords 𝓛 a ξ) ℤ :=
  aeval (Sum.elim (fun g => X (.inl g)) fun l => rename .inr (coord 𝓛 a ξ l)) P

variable {𝓛 a}

end AbcNumberFields.Relative.SystemOfState
