import ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.AutomaticContinuity

namespace ArtinSoluble.D.BoundaryPointRing

open P P.Disc IsLocalRing

variable {p : ℕ} [Fact p.Prime] {O R σ : Type} [CommRing O] [Algebra O (PadicAlgCl p)] [CommRing R] [Algebra O R] [Fintype σ]
  [IsInt p O] [CA.IsCNL O] [IsDomain O] [CA.IsCNL R] [Nonempty (R →ₐ[O] O)]

theorem norm_char_sub (χ : Chars p σ) (g) : ‖(χ g).1 - 1‖ < 1 := by
  have h : Continuous fun a : ℤ_[p] => Multiplicative.ofAdd (a • g.toAdd) := continuous_ofAdd.comp (by fun_prop)
  have k : Continuous fun g => (χ g).1 := by fun_prop
  obtain ⟨κ, e⟩ : ∃ κ : AddChar ℤ_[p] (PadicAlgCl p), ∀ a, (χ (.ofAdd (a • g.toAdd))).1 = κ a :=
    ⟨⟨fun a => (χ (.ofAdd (a • g.toAdd))).1, by simp, by simp [add_smul]⟩, fun _ => rfl⟩
  have k := k.comp' h
  simp only [e] at k
  have := norm_addChar_lt κ k
  rwa [← e, one_smul, ofAdd_toAdd] at this

end ArtinSoluble.D.BoundaryPointRing
