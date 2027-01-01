import Functoriality.SmallRank.PadicGroups.HyperspecialSubgroups.UnitsAreNorms
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs

open scoped NumberField TensorProduct WithZeroTopology
open IsDedekindDomain NumberField AutomorphyLiftingStatement Matrix WithZero


namespace DefiniteUnitaryGroup
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  (C : AdConj E) {w : Pl E} (hw : conjPlace E w = w) {n : ℕ}

@[reducible] noncomputable def placeCompletionStarRing : StarRing (Ew E w) where
  star := cw C hw
  star_involutive := localConj_localConj₂ C hw hw
  star_mul x y := (map_mul _ x y).trans (mul_comm _ _)
  star_add := map_add _

@[reducible] noncomputable def localAlgebraStarRing : StarRing (LocalAlgebraAt B w) where
  star := localDagger C hw
  star_involutive := localDagger_localDagger C hw hw
  star_mul := localDagger_mul C hw
  star_add := map_add _

def DaggerIsConjTranspose (ψ : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w)) : Prop :=
  ∀ x, ψ (localDagger C hw x) = (ψ x)ᵀ.map (cw C hw)

theorem exists_moved : ∃ a : Ew E w, Valued.v a ≤ 1 ∧ cw C hw a ≠ a := by
  by_contra! h
  refine IsCMField.complexConj_ne_one E (AlgEquiv.ext fun e => ?_)
  have h' : ∀ a : 𝓞 E, IsCMField.complexConj E (algebraMap _ E a) = algebraMap _ E a := fun a => by
    have := h (algebraMap E _ (algebraMap _ E a)) (by rw [v_alg]; exact w.valuation_le_one a)
    rw [cw_algebraMap_eq_algebraMap_star] at this
    exact (algebraMap E (Ew E w)).injective this
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) e
  simp [h']

theorem exists_localUnitarySubgroup_component_eq (a : LocalAlgebraAt B w) (h : localDagger C hw a * a = 1) (h' : a * localDagger C hw a = 1) :
    ∃ g ∈ LocalUnitarySubgroup₂ B C w, pr B w g.1.1 = a := by
  have h1 : pr B w (1 + singleAdelicAlgebra w (a - 1)) = a := by simp [-map_sub]
  have h2 : ∀ u, u ≠ w → pr B u (1 + singleAdelicAlgebra w (a - 1)) = 1 := fun u hu => by
    simp [-map_sub, pr_singleAdelicAlgebra_ne hu]
  obtain ⟨g, hg⟩ := exists_G C (1 + singleAdelicAlgebra w (a - 1)) fun u => by
    by_cases hu : u = w
    · subst hu
      have : ∀ u' (e : conjPlace E u' = u), u' = u → localDagger C e (pr B u' (1 + singleAdelicAlgebra u (a - 1))) = localDagger C hw a := by
        rintro _ _ rfl; rw [h1]
      rw [this _ _ hw, h1]; exact ⟨h, h'⟩
    · rw [h2 u hu, h2 _ fun e => hu (cPl_inj (e.trans hw.symm)), localDagger_one]; simp
  exact ⟨g, (mem_localUnitarySubgroup_iff₂ C).2 fun u hu _ => by rw [hg, h2 u hu], by rw [hg, h1]⟩

theorem pr_inv (g : FiniteAdelicUnitaryGroup₄ B C) : pr B w (g⁻¹).1.1 = localDagger C hw (pr B w g.1.1) := by
  rw [← dagger_eq_inv_of_unitary, pr_dagger_eq_localDagger C hw]

end

end DefiniteUnitaryGroup
