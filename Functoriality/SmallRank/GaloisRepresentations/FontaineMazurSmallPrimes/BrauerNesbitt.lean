import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.QuadraticStep
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.Hypotheses
import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.ImageOfTwist
import Functoriality.SmallRank.EtaleCohomology.PicardLefschetz.DworkHypersurface
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.BigImage
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.BrauerNesbittIrreducible
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.MonodromyElements
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.DecompositionAndGeometricGroups
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.FontaineMazurCoprimeCase

def BrauerNesbittIrreducibleAnyChar : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ) (H : Type) [Group H] (ρ₁ ρ₂ : H →* GL (Fin n) K),
  (∀ h, (ρ₁ h).val.trace = (ρ₂ h).val.trace) →
  (∀ V : Submodule K (Fin n → K), (∀ h, ∀ v ∈ V, (ρ₁ h).val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) →
  ∃ X : GL (Fin n) K, ∀ h, ρ₂ h = X * ρ₁ h * X⁻¹

section
open DworkFamily.M DworkFamily.M.MonodromyDecompositionGroup
def SpecialLinearLargeFieldBound : Prop := ∀ (m p f : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k],
  0 < f → 3 ≤ m → 4 * m ^ 2 + m + 23 < p ^ f →
  Finite (LarsenPinkRootElements.SpecialFixedSubgroup (DworkFamily.F.BigMonodromyFqLemmas.IterateFrobeniusGL m p f k)) ∧ ⁅LarsenPinkRootElements.SpecialFixedSubgroup (DworkFamily.F.BigMonodromyFqLemmas.IterateFrobeniusGL m p f k), LarsenPinkRootElements.SpecialFixedSubgroup (DworkFamily.F.BigMonodromyFqLemmas.IterateFrobeniusGL m p f k)⁆ = LarsenPinkRootElements.SpecialFixedSubgroup (DworkFamily.F.BigMonodromyFqLemmas.IterateFrobeniusGL m p f k) ∧
    IsSimpleGroup (LarsenPinkRootElements.SpecialFixedSubgroup (DworkFamily.F.BigMonodromyFqLemmas.IterateFrobeniusGL m p f k) ⧸ Subgroup.center (LarsenPinkRootElements.SpecialFixedSubgroup (DworkFamily.F.BigMonodromyFqLemmas.IterateFrobeniusGL m p f k))) ∧
    ∀ g : LarsenPinkRootElements.SpecialFixedSubgroup (DworkFamily.F.BigMonodromyFqLemmas.IterateFrobeniusGL m p f k), g ∈ Subgroup.center (LarsenPinkRootElements.SpecialFixedSubgroup (DworkFamily.F.BigMonodromyFqLemmas.IterateFrobeniusGL m p f k)) →
      (g : GL (Fin m) k) ∈ Subgroup.center _
end

section
open DworkFamily.DworkMonodromyAllRanks DworkFamily.M
def DworkBigImageSmallPrime : Prop := ∀ n : ℕ, 3 ≤ n → ∃ C : ℕ, ∀ (N u p f : ℕ) (e : ℕ → ℕ) [Fact p.Prime] (j : Qb →+* Ql p)
  (J : Jac p j) (F : Fam N n u p j J), IsDworkParameterAnyRank N n u → DworkPicardLefschetz.PLr N n p F.rhob → Q.HasPrimesOfPrescribedOrder n N u C e → Nat.Coprime n N →
  0 < f → p ^ f ≡ 1 [MOD N] → ¬ p ∣ 2 * n → ¬ (p - 1) ∣ (n - 1) → ¬ (p - 1) ∣ n →
  (∀ a b : ℕ, (p : ZMod N) ^ a * (u : ZMod N) ^ b ≠ -1) →
  (∀ a b : ℕ, (p : ZMod N) ^ a = (u : ZMod N) ^ b → (p : ZMod N) ^ a = 1) →
  ∃ (X : GL (Fin n) (kl p)) (f' : ℕ), 0 < f' ∧ f' ∣ f ∧ p ^ f' ≡ 1 [MOD N] ∧
    (∀ h : GL (Fin n) (kl p), HasFrobeniusFixedEntries (p ^ f') h → h.val.det = 1 → ∃ g, Geo g ∧ F.rhob g = X⁻¹ * h * X) ∧
    ∀ g, ScalesParameterByRootOfUnity N n u g → ∃ c : (kl p)ˣ, HasFrobeniusFixedEntries (p ^ f') (c • (X * F.rhob g * X⁻¹))
end

end DworkFamily.FontaineMazurCoprimeCase
end
end
section

open scoped Matrix Pointwise Classical
open Matrix Polynomial

noncomputable section
namespace DworkFamily.FontaineMazurCoprimeCase
namespace FiniteFieldFormNonvanishing
open DworkFamily.M DworkFamily.M.MonodromyDecompositionGroup DworkFamily.F.BigMonodromyFqLemmas

variable {m p f : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]

lemma exists_finset_pow_fixed_card_eq [IsAlgClosed k] (hf : 0 < f) :
    ∃ S : Finset k, S.card = p ^ f ∧ ∀ x ∈ S, x ^ (p ^ f) = x := by
  have hpp : p.Prime := Fact.out
  have hq : 1 < p ^ f := Nat.one_lt_pow hf.ne' hpp.one_lt
  have P0 := FiniteField.X_pow_card_sub_X_ne_zero k hq
  have hsep : (X ^ (p ^ f) - X : k[X]).Separable :=
    galois_poly_separable p (p ^ f) (dvd_pow_self p hf.ne')
  refine ⟨(X ^ (p ^ f) - X : k[X]).roots.toFinset, ?_, fun x hx => ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),
      (IsAlgClosed.splits (X ^ (p ^ f) - X : k[X])).natDegree_eq_card_roots.symm,
      FiniteField.X_pow_card_sub_X_natDegree_eq k hq]
  · have h := (Polynomial.mem_roots P0).1 (Multiset.mem_toFinset.1 hx)
    simpa [Polynomial.IsRoot, sub_eq_zero] using h

lemma low_degree_forms_not_identically_zero_on_gl [IsAlgClosed k] (hf : 0 < f) (hq : 4 * m ^ 2 + m < p ^ f) :
    LarsenPinkRootElements.IsGenericSubgroup (LarsenPink.fix (IterateFrobeniusGL m p f k)) := by
  intro R d hd hR h0
  obtain ⟨S, hS, hSp⟩ := exists_finset_pow_fixed_card_eq (p := p) (k := k) hf
  have hD0 := Matrix.det_mvPolynomialX_ne_zero (Fin m) k
  have hdeg : ∀ i, (R * (Matrix.mvPolynomialX (Fin m) (Fin m) k).det).degreeOf i < S.card := fun i => by
    have h1 := MvPolynomial.degreeOf_le_totalDegree (R * (Matrix.mvPolynomialX (Fin m) (Fin m) k).det) i
    have h2 := MvPolynomial.totalDegree_mul R (Matrix.mvPolynomialX (Fin m) (Fin m) k).det
    have h3 := hR.totalDegree_le
    have h4 := det_tot (m := m) (k := k)
    rw [hS]
    omega
  have Q0 := MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _ (fun _ => S) hdeg fun x hx => by
    let M : Matrix (Fin m) (Fin m) k := Matrix.of fun i j => x (i, j)
    have hdet : MvPolynomial.eval x (Matrix.mvPolynomialX (Fin m) (Fin m) k).det = M.det := by
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp [M, Matrix.mvPolynomialX_apply]
    rw [map_mul, hdet]
    by_cases h : M.det = 0
    · rw [h, mul_zero]
    · have := h0 (Matrix.GeneralLinearGroup.mkOfDetNeZero M h) (mem_fix_Fq_iff_ratM.2 fun i j => hSp _ (hx (i, j)))
      have e : LarsenPink.ev (Matrix.GeneralLinearGroup.mkOfDetNeZero M h).val R = MvPolynomial.eval x R := by
        rw [LarsenPink.ev, MvPolynomial.aeval_eq_eval]
        rfl
      rw [e] at this
      rw [this, zero_mul]
  exact (mul_eq_zero.1 Q0).resolve_right hD0

end FiniteFieldFormNonvanishing

theorem specialLinearLargeFieldBound_holds : SpecialLinearLargeFieldBound := by
  intro m p f _ k _ _ _ hf hn3 hq
  exact LarsenPinkRootElements.simp LarsenPinkRootElements.transvectionGeneration_holds m p f k (DworkFamily.F.BigMonodromyFqLemmas.IterateFrobeniusGL m p f k) hn3 Fact.out (by omega) DworkFamily.F.BigMonodromyFqLemmas.kind_iterateFrobeniusGL
    (FiniteFieldFormNonvanishing.low_degree_forms_not_identically_zero_on_gl hf (by omega)) (DworkFamily.F.BigMonodromyFqLemmas.exists_isTransvection_fixed_iterateFrobeniusGL (by omega))

end DworkFamily.FontaineMazurCoprimeCase

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.DworkTraceIdentitySmallPrimes
open DworkFamily.M DworkFamily.DworkMonodromyAllRanks DworkFamily.FontaineMazurCoprimeCase

def TrIdX0 : Prop := ∀ (N n u p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (J : Jac p j) (F : Fam N n u p j J)
  (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (X0 : GL (Fin n) (kl p)), IsDworkParameterAnyRank N n u → ¬ p ∣ 2 * N → IsAdaptedBasisAtZero F p0 X0 →
  (∀ g, Geo g → IsDiagonalGL (X0⁻¹ * F.rhob g * X0)) →
  (∀ (t0 : Qb) (q : MoretBaillyTheory.PlaceOverPoint₂ t0) (g : GK), t0 ^ N = 1 → IsGeometricInertiaAt q g → F.rhob g = 1) →
  ∃ (θ : Fin n → G → (kl p)ˣ) (e : Fin n → ZMod N) (B : Finset ℕ),
    (∀ i, e i ≠ 0) ∧
    ∀ (P : Ideal Zb) (φ : G), P.IsMaximal → Off B P → (GaloisComparison.qq (cyc N) P).Prime → IsFrob (cyc N) P φ →
      ∀ s ∈ FQx P (GaloisComparison.qq (cyc N) P), s ≠ 1 →
        rs p (j ((-1) ^ (N - 2) * cnt N n u P (s ^ (GaloisComparison.qq (cyc N) P - 2)) 1 (GaloisComparison.qq (cyc N) P))) =
          ∑ i, ((θ i φ⁻¹ : (kl p)ˣ) : kl p) * rs p (j (chr N P (GaloisComparison.qq (cyc N) P) s)) ^ (e i).val

def KillX0 : Prop := ∀ (N n u p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (J : Jac p j)
  (θ : Fin n → G → (kl p)ˣ) (e : Fin n → ZMod N) (B : Finset ℕ),
  IsDworkParameterAnyRank N n u → ¬ p ∣ 2 * N → ¬ (p - 1) ∣ n → (∀ i, e i ≠ 0) →
  (∀ (P : Ideal Zb) (φ : G), P.IsMaximal → Off B P → (GaloisComparison.qq (cyc N) P).Prime → IsFrob (cyc N) P φ →
    ∀ s ∈ FQx P (GaloisComparison.qq (cyc N) P), s ≠ 1 →
      rs p (j ((-1) ^ (N - 2) * cnt N n u P (s ^ (GaloisComparison.qq (cyc N) P - 2)) 1 (GaloisComparison.qq (cyc N) P))) =
        ∑ i, ((θ i φ⁻¹ : (kl p)ˣ) : kl p) * rs p (j (chr N P (GaloisComparison.qq (cyc N) P) s)) ^ (e i).val) → False

def DworkMonodromyCaseOneTrivialInertia : Prop := ∀ (N n u p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (J : Jac p j) (F : Fam N n u p j J)
  (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (X0 : GL (Fin n) (kl p)), IsDworkParameterAnyRank N n u → ¬ p ∣ 2 * N → ¬ (p - 1) ∣ n → IsAdaptedBasisAtZero F p0 X0 →
  (∀ g, Geo g → IsDiagonalGL (X0⁻¹ * F.rhob g * X0)) →
  (∀ (t0 : Qb) (q : MoretBaillyTheory.PlaceOverPoint₂ t0) (g : GK), t0 ^ N = 1 → IsGeometricInertiaAt q g → F.rhob g = 1) → False

def DworkBigImageSmallPrimeStrong : Prop := ∀ n : ℕ, 3 ≤ n → ∃ C : ℕ, ∀ (N u p f : ℕ) (e : ℕ → ℕ) [Fact p.Prime] (j : Qb →+* Ql p)
  (J : Jac p j) (F : Fam N n u p j J), IsDworkParameterAnyRank N n u → DworkPicardLefschetz.PLr N n p F.rhob → Q.HasPrimesOfPrescribedOrder n N u C e → Nat.Coprime n N →
  0 < f → p ^ f ≡ 1 [MOD N] → ¬ p ∣ 2 * n → ¬ (p - 1) ∣ n →
  (∀ a b : ℕ, (p : ZMod N) ^ a * (u : ZMod N) ^ b ≠ -1) →
  (∀ a b : ℕ, (p : ZMod N) ^ a = (u : ZMod N) ^ b → (p : ZMod N) ^ a = 1) →
  ∃ (X : GL (Fin n) (kl p)) (f' : ℕ), 0 < f' ∧ f' ∣ f ∧ p ^ f' ≡ 1 [MOD N] ∧
    (∀ h : GL (Fin n) (kl p), HasFrobeniusFixedEntries (p ^ f') h → h.val.det = 1 → ∃ g, Geo g ∧ F.rhob g = X⁻¹ * h * X) ∧
    ∀ g, ScalesParameterByRootOfUnity N n u g → ∃ c : (kl p)ˣ, HasFrobeniusFixedEntries (p ^ f') (c • (X * F.rhob g * X⁻¹))

end DworkFamily.DworkTraceIdentitySmallPrimes

end
end
section

namespace DworkFamily.DworkTraceIdentitySmallPrimes

theorem dworkMonodromyCaseOneTrivialInertia_of (tr : TrIdX0) (kx : KillX0) : DworkMonodromyCaseOneTrivialInertia := by
  intro N n u p _ j J F p0 X0 hpar hp hd2 hat hgeo hC
  obtain ⟨θ, e, B, he, hid⟩ := tr N n u p j J F p0 X0 hpar hp hat hgeo hC
  exact kx N n u p j J θ e B hpar hp hd2 he hid

end DworkFamily.DworkTraceIdentitySmallPrimes
end
section

open scoped Matrix Pointwise Classical commutatorElement
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
open Matrix

noncomputable section
namespace DworkFamily.FontaineMazurCoprimeCase.GoursatScalarPairSmallPrime
open DworkFamily.M DworkFamily.M.MonodromyDecompositionGroup DworkFamily.F.BigMonodromyFqLemmas

theorem exists_preimage_scalar_pair_goursat (specialLinearLargeFieldBound_holds : DworkFamily.FontaineMazurCoprimeCase.SpecialLinearLargeFieldBound) (gour : GoursatSimpleFactor) {n p l f : ℕ} [Fact p.Prime] [Fact l.Prime] {k₁ k₂ : Type} [Field k₁]
    [Field k₂] [IsAlgClosed k₁] [IsAlgClosed k₂] [CharP k₁ p] [CharP k₂ l] {E : Type} [Group E]
    (Y₁ : E →* GL (Fin n) k₁) (Y₂ : E →* GL (Fin n) k₂) (hf : 0 < f) (hn3 : 3 ≤ n)
    (hp : 4 * n ^ 2 + n + 23 < p ^ f) (hl4 : 4 * n ^ 2 + n + 23 < l) (hl : (p ^ f) ^ n ^ 2 < l)
    (a1 : ∀ e, ∃ c : k₁ˣ, HasFrobeniusFixedEntries (p ^ f) (c • Y₁ e))
    (a2 : ∀ h : GL (Fin n) k₁, HasFrobeniusFixedEntries (p ^ f) h → h.val.det = 1 → ∃ e, Y₁ e = h)
    (b1 : ∀ e, ∃ c : k₂ˣ, HasFrobeniusFixedEntries l (c • Y₂ e))
    (b2 : ∀ h : GL (Fin n) k₂, HasFrobeniusFixedEntries l h → h.val.det = 1 → ∃ e, Y₂ e = h)
    (s : GL (Fin n) k₁) (hs : s ∈ LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL n p f k₁)) :
    ∃ e, (∃ c : k₁ˣ, Y₁ e = c • s) ∧ ∃ c' : k₂ˣ, Y₂ e = c' • 1 := by
  obtain ⟨fin, com, sim, ce⟩ := specialLinearLargeFieldBound_holds n p f k₁ hf hn3 hp
  obtain ⟨-, com₂, -, -⟩ := special_fixed_frobeniusGL_simple_and_center (p := l) (k := k₂) hn3 hl4
  let D : Subgroup E := commutator E
  let Z₁ : D →* GL (Fin n) k₁ := Y₁.comp D.subtype
  let Z₂ : D →* GL (Fin n) k₂ := Y₂.comp D.subtype
  have i₁ : ∀ d : D, Z₁ d ∈ LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL n p f k₁) := fun d =>
    comm_in _ Y₁ (fun e => by
      obtain ⟨c, hc⟩ := a1 e
      exact ⟨c, mem_fix_Fq_iff_ratM.2 hc⟩) d.2
  have i₂ : ∀ d : D, Z₂ d ∈ LarsenPinkRootElements.SpecialFixedSubgroup (Fr n l k₂) := fun d =>
    comm_in _ Y₂ (fun e => by
      obtain ⟨c, hc⟩ := b1 e
      exact ⟨c, mem_fix.2 hc⟩) d.2
  have s₁ : ∀ h ∈ LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL n p f k₁), ∃ d : D, Z₁ d = h := fun h hh => by
    obtain ⟨d, hd, e⟩ := comm_surj com Y₁
      (fun h hh => a2 h (mem_special_fixed_iterateFrobeniusGL_iff.1 hh).1 (mem_special_fixed_iterateFrobeniusGL_iff.1 hh).2) hh
    exact ⟨⟨d, hd⟩, e⟩
  have s₂ : ∀ h ∈ LarsenPinkRootElements.SpecialFixedSubgroup (Fr n l k₂), ∃ d : D, Z₂ d = h := fun h hh => by
    obtain ⟨d, hd, e⟩ := comm_surj com₂ Y₂
      (fun h hh => b2 h (mem_special_fixed_frobeniusGL_iff.1 hh).1 (mem_special_fixed_frobeniusGL_iff.1 hh).2) hh
    exact ⟨⟨d, hd⟩, e⟩
  let G₁ : Type := LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL n p f k₁) ⧸ Subgroup.center (LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL n p f k₁))
  let ρ : D →* LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL n p f k₁) := Z₁.codRestrict _ i₁
  let π : D →* G₁ := (QuotientGroup.mk' _).comp ρ
  let K : Subgroup D := (Subgroup.center (GL (Fin n) k₂)).comap Z₂
  have hcard : Nat.card G₁ < l :=
    ((Nat.card_le_card_of_surjective _ QuotientGroup.mk_surjective).trans (card_special_fixed_iterateFrobeniusGL_le hf)).trans_lt hl
  have psurj : ∀ a : G₁, ∃ e, π e = a := fun a => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨e, he⟩ := s₁ x.1 x.2
    have e2 : ρ e = x := Subtype.ext he
    exact ⟨e, by show (QuotientGroup.mk (ρ e) : G₁) = QuotientGroup.mk x; rw [e2]⟩
  have nonab : ∃ a b : G₁, a * b ≠ b * a := by
    by_contra h
    push Not at h
    have hle : ⁅LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL n p f k₁), LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL n p f k₁)⁆ ≤
        (Subgroup.center (LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL n p f k₁))).map (LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL n p f k₁)).subtype :=
      Subgroup.commutator_le.2 fun g₁ h₁ g₂ h₂ => ⟨⁅(⟨g₁, h₁⟩ : LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL n p f k₁)), ⟨g₂, h₂⟩⁆, by
        refine (QuotientGroup.eq_one_iff _).1 ?_
        have := map_commutatorElement (QuotientGroup.mk' (Subgroup.center (LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL n p f k₁))))
          (⟨g₁, h₁⟩ : LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL n p f k₁)) ⟨g₂, h₂⟩
        rw [QuotientGroup.mk'_apply] at this
        rw [this, commutatorElement_eq_one_iff_mul_comm]
        exact h _ _, rfl⟩
    have all : ∀ y : LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL n p f k₁), (QuotientGroup.mk y : G₁) = 1 := fun y => by
      obtain ⟨z, hz, e⟩ := hle (by rw [com]; exact y.2)
      have : z = y := Subtype.ext e
      rw [← this]
      exact (QuotientGroup.eq_one_iff _).2 hz
    obtain ⟨a, b, hab⟩ := sim.toNontrivial.exists_pair_ne
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    exact hab ((all a).trans (all b).symm)
  obtain ⟨a₀, b₀, hab⟩ := nonab
  have g := gour G₁ (D ⧸ K) (π.prod (QuotientGroup.mk' K)).range
    (fun a => by
      obtain ⟨e, he⟩ := psurj a
      exact ⟨QuotientGroup.mk e, e, Prod.ext he rfl⟩)
    (fun b => by
      obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective b
      exact ⟨π e, e, rfl⟩)
    sim ⟨a₀, b₀, hab⟩ (by
      rintro ⟨φ, hφ⟩
      have hk := kill (G₁ := G₁) hcard hn3 (by omega) Z₂ (φ.comp (QuotientGroup.mk' K)) (fun e he => by
        have : (QuotientGroup.mk e : D ⧸ K) = 1 := (QuotientGroup.eq_one_iff e).2 he
        show φ (QuotientGroup.mk e) = 1
        rw [this, map_one])
        (fun e => ⟨1, by rw [one_smul]; exact (mem_special_fixed_frobeniusGL_iff.1 (i₂ e)).1⟩)
        (fun h h1 h2 => s₂ h (mem_special_fixed_frobeniusGL_iff.2 ⟨h1, h2⟩))
      obtain ⟨a, rfl⟩ := hφ a₀
      obtain ⟨b, rfl⟩ := hφ b₀
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
      have := hk a b
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at this
      exact hab this)
  obtain ⟨e, he⟩ := g (QuotientGroup.mk ⟨s, hs⟩)
  have h1 : π e = QuotientGroup.mk ⟨s, hs⟩ := congrArg Prod.fst he
  have h2 : (QuotientGroup.mk e : D ⧸ K) = 1 := congrArg Prod.snd he
  have eK : e ∈ K := (QuotientGroup.eq_one_iff e).1 h2
  obtain ⟨c', hc'⟩ := center_smul (by omega) eK
  have h5 := QuotientGroup.eq.1 h1
  obtain ⟨t, ht⟩ := center_smul (by omega) (ce _ h5)
  have hst : s = t • Z₁ e := by
    have : (Z₁ e)⁻¹ * s = t • 1 := ht
    rw [inv_mul_eq_iff_eq_mul] at this
    rw [this]
    apply Units.ext
    simp
  refine ⟨e.1, ⟨t⁻¹, ?_⟩, c', hc'⟩
  rw [hst, inv_smul_smul]
  rfl

lemma big_q {n N u C p : ℕ} {e : ℕ → ℕ} [Fact p.Prime] (hn : 3 ≤ n)
    (hP : Q.HasPrimesOfPrescribedOrder n N u (max C (4 * n ^ 2 + n + 23)) e) (f : ℕ) (hf : 0 < f) (h : p ^ f ≡ 1 [MOD N]) :
    4 * n ^ 2 + n + 23 < p ^ f := by
  obtain ⟨-, h2, h3, -⟩ := hP n dvd_rfl (by omega)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h1 : 2 ≤ p ^ f := hp2.trans (Nat.le_self_pow hf.ne' p)
  have hd : N ∣ p ^ f - 1 := (Nat.modEq_iff_dvd' (by omega)).1 h.symm
  have := Nat.le_of_dvd (by omega) (h2.trans hd)
  have := (le_max_right C (4 * n ^ 2 + n + 23)).trans_lt h3
  omega

end DworkFamily.FontaineMazurCoprimeCase.GoursatScalarPairSmallPrime

end
end
