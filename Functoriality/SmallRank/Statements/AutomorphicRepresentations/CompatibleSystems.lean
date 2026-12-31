import Functoriality.SmallRank.AutomorphicForms.Definitions.HypothesisBundles
section
open NumberField IsDedekindDomain Matrix Filter Polynomial
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalLiftingRing
structure Emb (M : Type) [Field M] [NumberField M] where
  e : ∀ (l : ℕ) [Fact l.Prime], HeightOneSpectrum (𝓞 M) → M →+* Ql l
  ind : ∀ (l : ℕ) [Fact l.Prime] (lam : HeightOneSpectrum (𝓞 M)), (l : 𝓞 M) ∈ lam.asIdeal →
    ∀ a : 𝓞 M, a ∈ lam.asIdeal ↔ ‖e l lam a‖ < 1
structure Sys (k : Fld) (M : Type) [Field M] [NumberField M] (n : ℕ) where
  S : Finset (HeightOneSpectrum (𝓞 k))
  Q : HeightOneSpectrum (𝓞 k) → M[X]
  r : ∀ (l : ℕ) [Fact l.Prime], HeightOneSpectrum (𝓞 M) → Rep n (Ol l)
  H : (k →+* AlgebraicClosure M) → Multiset ℤ
section
variable {k : Fld} [NumberField k] {M : Type} [Field M] [NumberField M] {n : ℕ}
structure Sys.IsWeaklyCompatibleSystem (E : Emb M) (R : Sys k M n) : Prop where
  mon : ∀ v ∉ R.S, (R.Q v).Monic ∧ (R.Q v).natDegree = n
  rep : ∀ (l : ℕ) [Fact l.Prime] lam, (l : 𝓞 M) ∈ lam.asIdeal →
    IsRep (Gal k) (R.r l lam) ∧ IsSemisimpleOn₂ (Gal k) (gen (R.r l lam))
  ne : ∀ (l : ℕ) [Fact l.Prime] lam, (l : 𝓞 M) ∈ lam.asIdeal → ∀ P hP, (ptk k P hP).v ∉ R.S →
    (l : Zb) ∉ P → Unram k P (gen (R.r l lam)) ∧ ∀ φ, IsFrob k P φ →
      (gen (R.r l lam) φ⁻¹).val.charpoly = (R.Q (ptk k P hP).v).map (E.e l lam)
  dR : ∀ (l : ℕ) [Fact l.Prime] lam, (l : 𝓞 M) ∈ lam.asIdeal → ∀ P hP, (l : Zb) ∈ P →
    (∃ h, PadicHodge.deRhamWithHodgeTateWeights n l k P (R.r l lam) h) ∧ ((ptk k P hP).v ∉ R.S → PadicHodge.cris n l k P (R.r l lam))
  card : ∀ τ, (R.H τ).card = n
  ht : ∀ (l : ℕ) [Fact l.Prime] lam, (l : 𝓞 M) ∈ lam.asIdeal → ∀ j : AlgebraicClosure M →+* Ql l,
    j.comp (algebraMap M _) = E.e l lam → ∀ τ, PadicHodge.ht k (gen (R.r l lam)) (j.comp τ) = R.H τ
def Sys.Reg (R : Sys k M n) : Prop := ∀ τ, (R.H τ).Nodup
def Sys.Irr (R : Sys k M n) : Prop := ∃ 𝓛, HasDirichletDensityOne 𝓛 ∧ ∀ (l : ℕ) [Fact l.Prime] lam,
  (l : 𝓞 M) ∈ lam.asIdeal → l ∈ 𝓛 → AutomorphyLiftingStatement.Irr (Gal k) (gen (R.r l lam))
end
section
variable {n l : ℕ} [Fact l.Prime]
def oE (E : Cf l) : OE E →+* Ol l := Subring.inclusion (T := (Ol l).toSubring) inf_le_right
abbrev ContinuousLocalEmbedding (x : Pt) (l : ℕ) [Fact l.Prime] : Type := {τ : x.K →+* Ql l // Continuous τ}
end
def Cusp.IsFin {K : Type} [Field K] [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) (ρ : Rp (FiniteAdelicGLAwayFrom (K := K) ∅ n)) :
    Prop := ρ.Good ∧ ∃ j : ρ.Y →ₗ[ℂ] (GA K (Fin n) → ℂ), j ≠ 0 ∧ (∀ y, j y ∈ π.fin) ∧
  ∀ g y, j (ρ.π g y) = SymplecticTransfer.rt (1, g.1) (j y)
end AutomorphicRepresentationsGL
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.LB
open AutomorphyLiftingStatement
variable {n l : ℕ} [Fact l.Prime] {K : Subfield (kl l)}
theorem char_kl : CharP (kl l) l := by
  refine (CharP.charP_iff_prime_eq_zero Fact.out).2 ?_
  rw [← map_natCast (IsLocalRing.residue (Ol l)), IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff, ← (Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one]
  show Valued.v ((l : ℕ) : Ql l) < 1
  rw [PadicAlgCl.valuation_p]
  have := (Fact.out : l.Prime).one_lt
  rw [one_div]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast this)
end AutomorphicRepresentationsGL.LB
end
end
