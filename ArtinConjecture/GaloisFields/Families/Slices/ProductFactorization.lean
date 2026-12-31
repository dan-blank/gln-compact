import ArtinConjecture.GaloisFields.Statements.ZetaTower.CriticalForms
set_option autoImplicit false
open Filter ArtinSoluble ArtinSoluble.Z
noncomputable section
namespace ArtinGaloisProofs.SlicePointFormSelection

theorem pi_factor {n : ℕ} {Λ : Fin (n + 1) → Type} [∀ i, CommRing (Λ i)] {K : Type} [CommRing K] [IsDomain K]
    (f : (∀ i, Λ i) →+* K) : ∃ i, ∃ g : Λ i →+* K, f = g.comp (Pi.evalRingHom Λ i) := by
  classical
  let e : Fin (n + 1) → (∀ i, Λ i) := fun i => Pi.single i 1
  have hsum : ∑ i, e i = 1 := by
    funext j; simp [e, Finset.sum_apply, Pi.single_apply]
  have hidem : ∀ i, f (e i) * f (e i) = f (e i) := fun i => by
    rw [← map_mul]; congr 1; funext j; by_cases h : j = i
    · subst h; simp [e]
    · simp [e, Pi.single_apply, h]
  have h01 : ∀ i, f (e i) = 0 ∨ f (e i) = 1 := fun i => by
    have := hidem i
    have h2 : f (e i) * (f (e i) - 1) = 0 := by rw [mul_sub, mul_one, this, sub_self]
    rcases mul_eq_zero.1 h2 with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.1 h)
  obtain ⟨i, hi⟩ : ∃ i, f (e i) = 1 := by
    by_contra hno
    push Not at hno
    have : f (∑ i, e i) = 0 := by
      rw [map_sum]; exact Finset.sum_eq_zero fun i _ => (h01 i).resolve_right (hno i)
    rw [hsum, map_one] at this; exact one_ne_zero this
  have key : ∀ b : ∀ j, Λ j, f b = f (Pi.single i (b i)) := fun b => by
    have : b * e i = Pi.single i (b i) := by
      funext j; by_cases h : j = i
      · subst h; simp [e]
      · simp [e, Pi.single_apply, h]
    rw [← this, map_mul, hi, mul_one]
  let g : Λ i →+* K :=
    { toFun := fun a => f (Pi.single i a)
      map_one' := hi
      map_mul' := fun a b => by rw [← map_mul, ← Pi.single_mul]
      map_zero' := by simp
      map_add' := fun a b => by rw [← map_add, ← Pi.single_add] }
  refine ⟨i, g, ?_⟩
  refine RingHom.ext fun b => ?_
  show f b = f (Pi.single i (b i))
  exact key b

end ArtinGaloisProofs.SlicePointFormSelection
