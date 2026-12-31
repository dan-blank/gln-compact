import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalProperties
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup

theorem ex_half {X : Type} (c : X → X) (hc : ∀ x, c (c x) = x) (S U : Set X) (hS : ∀ x ∈ S, c x ≠ x ∧ c x ∈ S)
    (hU : U ⊆ S) (hU' : ∀ x ∈ U, c x ∉ U) :
    ∃ T : Set X, U ⊆ T ∧ (∀ x, x ∈ S ↔ x ∈ T ∨ c x ∈ T) ∧ ∀ x ∈ T, c x ∉ T := by
  let _ : LinearOrder X := linearOrderOfSTO WellOrderingRel
  refine ⟨{x | x ∈ U ∨ (x ∈ S ∧ c x ∉ U ∧ x < c x)}, fun x h => .inl h, fun x => ⟨fun h => ?_, ?_⟩, ?_⟩
  · by_cases a : x ∈ U
    · exact .inl (.inl a)
    by_cases b : c x ∈ U
    · exact .inr (.inl b)
    rcases lt_or_gt_of_ne (hS x h).1 with e | e
    · exact .inr (.inr ⟨(hS x h).2, by rwa [hc], by rwa [hc]⟩)
    · exact .inl (.inr ⟨h, b, e⟩)
  · rintro ((h | h) | h | h)
    · exact hU h
    · exact h.1
    · exact hc x ▸ (hS _ (hU h)).2
    · exact hc x ▸ (hS _ h.1).2
  · rintro x (h | h) (h' | h')
    · exact hU' x h h'
    · exact h'.2.1 (by rwa [hc])
    · exact h.2.1 h'
    · exact lt_asymm h.2.2 (by simpa only [hc] using h'.2.2)

variable {k : Fld} [NumberField k] [IsCMField k]
  {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B] [FiniteDimensional k B] {n : ℕ}
  {C : AdConj k} {S : Finset (Pl k)} {l : ℕ} [Fact l.Prime] (Z : Setup n B C S) (ι : Ql l ≃+* ℂ)

structure LT (u : Pl k) where
  d : ℕ
  ρ : FiniteAdelicUnitaryGroup₄ B C →* Mat d (Ol l)
  i₀ : Fin d
  loc : ∀ g, prG C u g = 1 → ρ g = 1
  opn : IsOpen {g | ρ g = 1}
  irr : WeilDeligneTheory.Irred ((RingHom.mapMatrix (algebraMap (Ol l) (Ql l))).toMonoidHom.comp ρ)
  dg : ∀ x ∈ Z.F.K, ∀ a b, a ≠ b → ρ x a b = 0
  mo : ∀ i, ∃ g ∈ LocalUnitarySubgroup₂ B C u, ∀ b, ρ g i₀ b = if b = i then 1 else 0

theorem irred_one {H K : Type} [Group H] [Field K] (ρ : H →* Mat 1 K) : WeilDeligneTheory.Irred ρ :=
  ⟨one_pos, fun V _ => (isSimpleModule_iff_finrank_eq_one.2 (by simp)).eq_bot_or_eq_top V⟩

noncomputable def LT.one (u : Pl k) : LT (l := l) Z u :=
  ⟨1, 1, 0, fun _ _ => rfl, by simp, irred_one _, fun _ _ a b h => (h (Subsingleton.elim a b)).elim,
    fun i => ⟨1, one_mem _, fun b => by simp [Subsingleton.elim b i, Subsingleton.elim 0 i]⟩⟩

theorem isHighestWeightRep_one : IsHighestWeightRep (n := n) (d := 1) 0 1 :=
  ⟨⟨0, fun _ _ => 1, fun g i j => by simp [Subsingleton.elim i j]⟩, irred_one _, 1, by simp,
    fun b _ => by simp⟩

end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions
open CellEstimates.HeckeCongruences (forms StabTriv)
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup

variable {k : Fld} [NumberField k] [IsCMField k]
  {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B] [FiniteDimensional k B] {n : ℕ}
  {C : AdConj k} {S : Finset (Pl k)} {l : ℕ} [Fact l.Prime] (Z : Setup n B C S) (ι : Ql l ≃+* ℂ)

theorem piHom_one {Γ J : Type} [Group Γ] [Fintype J] [DecidableEq J] {d : J → ℕ}
    (τ : ∀ j, Γ →* Mat (d j) ℂ) {g : Γ} (h : ∀ j, τ j g = 1) : piHom τ g = 1 := by
  rw [← map_one (piHom τ)]
  ext a b
  change ∏ j, τ j g _ _ = ∏ j, τ j 1 _ _
  simp [h]

theorem nat_c (w : Pl k) (N : ℕ) : (N : 𝓞 k) ∈ (conjPlace k w).asIdeal ↔ (N : 𝓞 k) ∈ w.asIdeal := by
  simp [conjPlace, Ideal.mem_comap]

include Z in
theorem Setup.cen (w : Pl k) : Algebra.IsCentral (Ew k w) (LocalAlgebraAt B w) ∧
    Module.finrank (Ew k w) (LocalAlgebraAt B w) = n ^ 2 := by
  have := Z.D.central
  refine ⟨⟨fun x hx => ?_⟩, by rw [Module.finrank_baseChange, Z.D.dim]⟩
  obtain ⟨a, e⟩ := exists_eq_algebraMap_of_central_baseChange x fun y => ((Subalgebra.mem_center_iff.1 hx) y).symm
  exact ⟨a, e.symm⟩

variable {ι} {c : Coef B n C S l}
end DefiniteUnitaryGroup
end
