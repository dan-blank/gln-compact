import Functoriality.SmallRank.Statements.AutomorphicRepresentations.CompatibleSystems
import Functoriality.SmallRank.GaloisRepresentations.Automorphy.SolubleDescent
import Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
import Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.OrdinaryLifts
open NumberField IsDedekindDomain Matrix Filter Polynomial
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL.LB
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
variable {n : ℕ}
theorem ex_iota {A : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] (l : ℕ) [Fact l.Prime]
    (e : A →+* Ql l) (i : A →+* ℂ) : ∃ ι : Ql l ≃+* ℂ, ι.symm.toRingHom.comp i = e := by
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨σ, h⟩ := aut_ext (ι.toRingHom.comp e) i
  exact ⟨ι.trans σ, RingHom.ext fun a => (ι.trans σ).symm_apply_eq.2 (h a).symm⟩
variable {k : Fld} [NumberField k]
theorem natCast_mem_iff_of_under {v : HeightOneSpectrum (𝓞 k)} {P : Ideal Zb} (ho : P.under (𝓞 k) = v.asIdeal) {p : ℕ} :
    (p : Zb) ∈ P ↔ (p : 𝓞 k) ∈ v.asIdeal := by
  rw [← ho, Ideal.under_def, Ideal.mem_comap, map_natCast]
abbrev pv (k : Fld) [NumberField k] (P : Ideal Zb) (hP : P.IsMaximal) : HeightOneSpectrum (𝓞 k) := (ptk k P hP).v
theorem mem_pt {P hP} {p : ℕ} : (p : 𝓞 k) ∈ (pv k P hP).asIdeal ↔ (p : Zb) ∈ P :=
  (natCast_mem_iff_of_under (ptk k P hP).ov).symm
theorem natCast_mem_point_iff {v : HeightOneSpectrum (𝓞 k)} {p : ℕ} : (p : Zb) ∈ (ptV k v).P ↔ (p : 𝓞 k) ∈ v.asIdeal :=
  natCast_mem_iff_of_under (ptV k v).ov
def PrimesOverFinset₂ (k : Fld) [NumberField k] (B : Finset ℕ) : Finset (HeightOneSpectrum (𝓞 k)) :=
  Set.Finite.toFinset (s := {v | ∃ p ∈ B, p.Prime ∧ (p : 𝓞 k) ∈ v.asIdeal})
    (((B.filter Nat.Prime).finite_toSet.biUnion (t := fun p : ℕ =>
      {v : HeightOneSpectrum (𝓞 k) | v.asIdeal ∣ Ideal.span {(p : 𝓞 k)}})
      fun p hp => Ideal.finite_factors (I := Ideal.span {(p : 𝓞 k)}) (by
        rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
        exact (Finset.mem_filter.1 hp).2.ne_zero)).subset fun v ⟨p, a, b, c⟩ =>
      Set.mem_biUnion (Finset.mem_filter.2 ⟨a, b⟩) (Ideal.dvd_span_singleton.2 c))
theorem not_mem_badPlaces_iff {B v} : v ∉ PrimesOverFinset₂ k B ↔ Off B (ptV k v).P := by
  simp [PrimesOverFinset₂, Off, natCast_mem_point_iff]
instance instNumberFieldSubtypeComplexMemIntermediateFieldRatOfFiniteDimensional (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M] : NumberField M :=
  { to_finiteDimensional := inferInstance }
def Body (k : Fld) (R : ∀ (l : ℕ) [Fact l.Prime], (Ql l ≃+* ℂ) → Rep n (Ol l))
    (H : (k →+* ℂ) → Multiset ℤ) (B : Finset ℕ) (Q : Ideal Zb → ℂ[X]) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] ι, IsRep (Gal k) (R l ι) ∧
      IsSemisimpleOn₂ (Gal k) (gen (R l ι)) ∧ ∀ P : Ideal Zb, P.IsMaximal →
        ((l : Zb) ∉ P → Off B P → Unram k P (gen (R l ι)) ∧ ∀ φ, IsFrob k P φ →
          (gen (R l ι) φ⁻¹).val.charpoly.map ι.toRingHom = Q P) ∧
        ((l : Zb) ∈ P → PadicHodge.deRhamWithHodgeTateWeights n l k P (R l ι)
            (fun j => H (ι.toRingHom.comp (j.comp (algebraMap k Qb)))) ∧
          (Off B P → PadicHodge.cris n l k P (R l ι)))
variable {R : ∀ (l : ℕ) [Fact l.Prime], (Ql l ≃+* ℂ) → Rep n (Ol l)} {H : (k →+* ℂ) → Multiset ℤ}
  {B : Finset ℕ} {q : Ideal Zb → ℂ[X]} (h : Body k R H B q)
include h
theorem Body.fr {l : ℕ} [Fact l.Prime] (ι) : HasFr k ι (gen (R l ι)) fun P => (q P).roots :=
  (ForAlmostAllPrimes₂.and ⟨B, fun _ _ o => o⟩ (ae_off l Fact.out)).mono fun P hP o => by
    obtain ⟨u, c⟩ := ((h l ι).2.2 P hP).1 o.2 o.1
    refine ⟨u, fun φ hφ => ?_⟩
    beta_reduce
    rw [← c φ hφ]
    exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq ((charpoly_monic _).map _)
      IsAlgClosed.card_roots_eq_natDegree).symm
variable {M : IntermediateField ℚ ℂ} [FiniteDimensional ℚ M] (hq : ∀ P i, (q P).coeff i ∈ M) (K : GaloisRepresentationFacts) (Q : PadicHodgeFacts)
include hq K
theorem Body.iso {l : ℕ} [Fact l.Prime] {ι ι' : Ql l ≃+* ℂ} (e : ∀ a ∈ M, ι.symm a = ι'.symm a) :
    Iso (Gal k) (gen (R l ι)) (gen (R l ι')) := by
  have := (K.fr n l k ι _ _ inferInstance (isRep_genericFibre (h l ι).1) (h.fr ι)).2.2.2.2.2.2.2 (ι.symm.trans ι')
  rw [show ι.trans (ι.symm.trans ι') = ι' by ext; simp] at this
  refine K.bn n l k ι' _ _ _ inferInstance (isRep_genericFibre (h l ι).1) (isRep_genericFibre (h l ι').1) (h l ι).2.1 (h l ι').2.1 ?_ (h.fr ι')
  rwa [show (fun P => (q P).roots.map (ι.symm.trans ι')) = fun P => (q P).roots from
    funext fun P => roots_fix fun i => by simp [e _ (hq _ i)]] at this
include Q
omit hq K in
theorem Body.ht {l : ℕ} [Fact l.Prime] (ι) {r} (e : Iso (Gal k) (gen (R l ι)) r) (τ) :
    PadicHodge.ht k r τ = H (ι.toRingHom.comp τ) :=
  (Q.ht n l k _ r (fun τ => H (ι.toRingHom.comp τ)) e fun P hP hl => (((h l ι).2.2 P hP).2 hl).1).2 τ
theorem Body.inv {σ : ℂ ≃+* ℂ} (e : ∀ a ∈ M, σ a = a) (τ) : H (σ.toRingHom.comp τ) = H τ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota 2
  have i := h.iso hq K (ι := ι) (ι' := ι.trans σ) fun a ha => by simp [σ.symm_apply_eq.2 (e a ha).symm]
  have := (h.ht Q _ (.refl _ _) (ι.symm.toRingHom.comp τ)).symm.trans (h.ht Q ι i (ι.symm.toRingHom.comp τ))
  convert this using 2 <;> ext <;> simp
omit h hq K Q in
def uM (M : IntermediateField ℚ ℂ) : AlgebraicClosure M →ₐ[M] ℂ := IsAlgClosed.lift
end AutomorphicRepresentationsGL.LB
