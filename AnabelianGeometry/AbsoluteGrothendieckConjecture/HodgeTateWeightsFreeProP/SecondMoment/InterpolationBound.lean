import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.FourierInversion
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.FiniteOrderCharacters

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.D

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B Polynomial

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem sum_torsionChars_eq_sum_piFinset_nthRoots {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {d : ℕ}
    {g : Fin d → V} (hF : IsFreeProPBasis p V d g) (n : ℕ) [Fintype (PPowerTorsionChars p V n)]
    (G : (Fin d → ℂ_[p]) → ℂ_[p]) :
    ∑ ψ : PPowerTorsionChars p V n, G (fun j => (ψ.1 (g j) : ℂ_[p])) =
      ∑ ζ ∈ Fintype.piFinset (fun _ : Fin d => nthRootsFinset (p ^ n) (1 : ℂ_[p])), G ζ := by
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  refine Finset.sum_bij (fun ψ _ => fun j => (ψ.1 (g j) : ℂ_[p])) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ψ _
    refine Fintype.mem_piFinset.2 fun j => (mem_nthRootsFinset hN 1).2 ?_
    have := congrArg Units.val (ψ.2.2 (g j))
    simpa using this
  · intro ψ₁ _ ψ₂ _ h
    refine Subtype.ext (MonoidHom.ext fun v => Units.ext ?_)
    rw [char_eq_prod_pow_basisExponentHom p hF n ψ₁.1 ψ₁.2.1 ψ₁.2.2 v, char_eq_prod_pow_basisExponentHom p hF n ψ₂.1 ψ₂.2.1 ψ₂.2.2 v]
    exact Finset.prod_congr rfl fun j _ => by rw [congrFun h j]
  · intro ζ hζ
    have hζ' : ∀ j, ζ j ^ (p ^ n) = 1 := fun j =>
      (mem_nthRootsFinset hN 1).1 (Fintype.mem_piFinset.1 hζ j)
    obtain ⟨ψ, hψ⟩ := char_exists p hF n ζ hζ'
    exact ⟨ψ, Finset.mem_univ _, funext hψ⟩

theorem torsionChar_values_mem_piFinset_nthRoots {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {d : ℕ}
    (g : Fin d → V) (n : ℕ) (ψ : PPowerTorsionChars p V n) :
    (fun j => (ψ.1 (g j) : ℂ_[p])) ∈
      Fintype.piFinset (fun _ : Fin d => nthRootsFinset (p ^ n) (1 : ℂ_[p])) := by
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  refine Fintype.mem_piFinset.2 fun j => (mem_nthRootsFinset hN 1).2 ?_
  have := congrArg Units.val (ψ.2.2 (g j))
  simpa using this

theorem finite_PPowerTorsionChars {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {d : ℕ}
    {g : Fin d → V} (hF : IsFreeProPBasis p V d g) (n : ℕ) : Finite (PPowerTorsionChars p V n) := by
  refine Finite.of_injective (β := Fintype.piFinset
      (fun _ : Fin d => nthRootsFinset (p ^ n) (1 : ℂ_[p])))
    (fun ψ => ⟨fun j => (ψ.1 (g j) : ℂ_[p]), torsionChar_values_mem_piFinset_nthRoots p g n ψ⟩) ?_
  intro ψ₁ ψ₂ h
  have h' := congrArg Subtype.val h
  refine Subtype.ext (MonoidHom.ext fun v => Units.ext ?_)
  rw [char_eq_prod_pow_basisExponentHom p hF n ψ₁.1 ψ₁.2.1 ψ₁.2.2 v, char_eq_prod_pow_basisExponentHom p hF n ψ₂.1 ψ₂.2.1 ψ₂.2.2 v]
  exact Finset.prod_congr rfl fun j _ => by
    have := congrFun h' j
    simp only at this
    rw [this]

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.D
