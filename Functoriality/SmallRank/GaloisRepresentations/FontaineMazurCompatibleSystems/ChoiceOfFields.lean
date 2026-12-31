import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Hypotheses
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.SolubleTowers
import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.GrothendieckQuasiUnipotence
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.TraceIdentity
import Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.SplitAndUnramifiedPlaces
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.HeckeCharacter
import Functoriality.SmallRank.NumberFields.Towers.CMFields
import Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.QuadraticStep
import Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.SupportTransport
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.TwistedCountsIntegral
import Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.IsobaricSums
import Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.MonomialIrreducibility
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
namespace InitialDataFieldChoice
open PolarisedDeformation

lemma frob_root {K : Fld} {P : Ideal Zb} [hP : P.IsMaximal] {φ : G} (h : IsFrob K P φ) {e : ℕ}
    (he : (e : Zb) ∉ P) {z : Qb} (hz : z ^ e = 1) : φ z = z ^ GaloisComparison.qq K P := by
  have e0 : e ≠ 0 := by
    rintro rfl
    exact he (by simp)
  let y : Zb := ⟨z, IsIntegral.of_pow (Nat.pos_of_ne_zero e0) (hz ▸ isIntegral_one)⟩
  have hy : y ^ e = 1 := RingOfIntegers.ext hz
  have hyP : y ^ GaloisComparison.qq K P ∉ P := fun h' => hP.ne_top (by
    rw [Ideal.eq_top_iff_one, ← hy]
    exact P.pow_mem_of_mem (hP.isPrime.mem_of_pow_mem _ h') _ (Nat.pos_of_ne_zero e0))
  have h1 : (φ • y) ^ e = (y ^ GaloisComparison.qq K P) ^ e := by
    rw [← smul_pow', hy, smul_one, ← pow_mul, mul_comm, pow_mul, hy, one_pow]
  have := kummer_eq he hyP h1 (h.2 y)
  exact congrArg (fun x : Zb => (x : Qb)) this

lemma smul_max {P : Ideal Zb} (hP : P.IsMaximal) (g : G) : (g • P).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb g)

lemma qq_smul_le_of_normalizes {K : Fld} [FiniteDimensional ℚ K] {P : Ideal Zb} [hP : P.IsMaximal] {g : G}
    (h1 : ∀ x ∈ Gal K, g * x * g⁻¹ ∈ Gal K) : GaloisComparison.qq K (g • P) ≤ GaloisComparison.qq K P := by
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob K P
  have := smul_max hP g
  refine ke.qq_le_of_smul_sub_pow_mem (h1 _ hφ.1) (fun x => ?_) (WeilDeligneTheory.one_lt_residueCard₁₃ K P)
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : φ • g⁻¹ • x - (g⁻¹ • x) ^ GaloisComparison.qq K P ∈ P := hφ.2 (g⁻¹ • x)
  simpa [smul_sub, smul_pow', mul_smul] using this

lemma residueCard_smul_eq {K : Fld} [FiniteDimensional ℚ K] {P : Ideal Zb} [hP : P.IsMaximal] {g : G}
    (h1 : ∀ x ∈ Gal K, g * x * g⁻¹ ∈ Gal K) (h2 : ∀ x ∈ Gal K, g⁻¹ * x * g ∈ Gal K) :
    GaloisComparison.qq K (g • P) = GaloisComparison.qq K P := by
  refine le_antisymm (qq_smul_le_of_normalizes h1) ?_
  have := smul_max hP g
  have := qq_smul_le_of_normalizes (K := K) (P := g • P) (g := g⁻¹) (by simpa using h2)
  simpa using this

section sq
variable {F : Fld} [NumberField F]

lemma exists_finset_places_over_primes (T : Finset ℕ) : ∃ B₀ : Finset (AutomorphicTensorProduct.Pl F), ∀ (P : Ideal Zb) (hP : P.IsMaximal), ¬ Off T P →
    (pt F P hP).v ∈ B₀ := by
  have fin : {v : AutomorphicTensorProduct.Pl F | ∃ p ∈ T, p.Prime ∧ ((p : ℕ) : 𝓞 F) ∈ v.asIdeal}.Finite := by
    have : {v : AutomorphicTensorProduct.Pl F | ∃ p ∈ T, p.Prime ∧ ((p : ℕ) : 𝓞 F) ∈ v.asIdeal} ⊆
        ⋃ p ∈ T.filter Nat.Prime, {v : AutomorphicTensorProduct.Pl F | v.asIdeal ∣ Ideal.span {((p : ℕ) : 𝓞 F)}} := by
      rintro v ⟨p, pT, pp, pv⟩
      refine Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨pT, pp⟩)) ?_
      exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 pv)
    refine Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet _) fun p hp => ?_) this
    refine Ideal.finite_factors ?_
    have : p ≠ 0 := (Finset.mem_filter.1 hp).2.ne_zero
    simpa using this
  refine ⟨fin.toFinset, fun P hP o => ?_⟩
  simp only [Off, not_forall] at o
  obtain ⟨p, pT, pp, pP⟩ := o
  rw [not_not] at pP
  refine fin.mem_toFinset.2 ⟨p, pT, pp, ?_⟩
  show _ ∈ Ideal.under (𝓞 F) P
  rw [Ideal.under_def, Ideal.mem_comap, map_natCast]
  exact pP

lemma sq_loc (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) {B₀ : Finset (AutomorphicTensorProduct.Pl F)} (hQ : Q.Spl B₀) {P : Ideal Zb} (hP : P.IsMaximal)
    (hv : (pt F P hP).v ∈ B₀) : loc F P ≤ Gal Q.k := by
  obtain ⟨a, b, -⟩ := hQ _ hv
  exact (BaseChangeAndInduction.Q.splitIn_iff Q.le _).1 (AutomorphicTensorProduct.splitIn_trans _ _ _ a b) P hP rfl

lemma sq_fd (hFl : K.Fl) (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) : Fd Q.k := hFl.2.2.2.2.2.2.1 Q.k Q.base

lemma sq_spl (hFl : K.Fl) (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) {B₀ : Finset (AutomorphicTensorProduct.Pl F)} (hQ : Q.Spl B₀) {P : Ideal Zb} (hP : P.IsMaximal)
    (hv : (pt F P hP).v ∈ B₀) : Spl Q.k P := by
  obtain ⟨-, -, c⟩ := hQ _ hv
  exact ((hFl.2.2.2.2.2.2.2 Q.k P hP (sq_fd hFl Q)).1).2 (c _ (ke.under_place_point_of_le F Q.k P hP Q.le))

end sq
end InitialDataFieldChoice
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
namespace InitialDataFieldChoice
open PolarisedDeformation

lemma smul_nat (g : G) (m : ℕ) : g • (m : Zb) = (m : Zb) := map_natCast (MulSemiringAction.toRingHom G Zb g) m

lemma fd_top {K K' : Fld} (h : FieldTower₃ K K') (f : Fd K) : Fd K' := by
  rcases Relation.ReflTransGen.cases_tail h with e | ⟨M, -, d, s⟩
  · exact e ▸ f
  · exact s.2.1

end InitialDataFieldChoice
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
namespace InitialDataFieldChoice
open PolarisedDeformation

variable {p n : ℕ} [Fact p.Prime]

lemma c1_one {θ : G → (Ol p)ˣ} {g : G} (h : c1 θ g = 1) : θ g = 1 := by
  have := congrArg (fun x : GL (Fin 1) (Ol p) => x.val 0 0) h
  exact Units.ext (by simpa [TensorProductLifting.dg] using this)

end InitialDataFieldChoice
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
namespace InitialDataFieldChoice
open PolarisedDeformation

lemma ex_max {t : ℕ} (tp : t.Prime) : ∃ P : Ideal Zb, P.IsMaximal ∧ (t : Zb) ∈ P := by
  have hm : (Ideal.span {(t : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 tp).irreducible
  obtain ⟨Q, hQ, e⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) (Ideal.span {(t : ℤ)})
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (algebraMap ℤ Zb).injective_int]; exact bot_le)
  refine ⟨Q, hQ, ?_⟩
  have : (t : ℤ) ∈ Q.comap (algebraMap ℤ Zb) := e ▸ Ideal.mem_span_singleton_self _
  simpa using this

lemma coprime_residueCard {K : Fld} [FiniteDimensional ℚ K] {P : Ideal Zb} [hP : P.IsMaximal] {t : ℕ} (tp : t.Prime)
    (tP : (t : Zb) ∉ P) : t.Coprime (GaloisComparison.qq K P) := by
  obtain ⟨s, sp, sP⟩ := exists_prime_under P
  obtain ⟨a, -, ha⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ (bot_le : (⊥ : Fld) ≤ K) P
  have e : GaloisComparison.qq ⊥ P = s := AutomorphyLiftingStatement.card_bot sp hP sP
  rw [ha, e]
  refine Nat.Coprime.pow_right _ ((Nat.coprime_primes tp sp).2 ?_)
  rintro rfl
  exact tP sP

lemma split_mod {t N : ℕ} (tp : t.Prime) (Np : N.Prime) (ne : t ≠ N)
    (h : ∀ P : Ideal Zb, P.IsMaximal → (t : Zb) ∈ P → Dec P ≤ Gal (cyc N)) : t ≡ 1 [MOD N] := by
  obtain ⟨P, hP, tP⟩ := ex_max tp
  have := hP
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob ⊥ P
  have hr : (N : Zb) ∉ P := fun c => ne (CharactersWithLocalConditions.prime_unique hP.ne_top Np tp c tP).symm
  obtain ⟨ζ, hζ⟩ := SolubleExtensionTower.ex_prim Np
  have m : φ ∈ Gal (cyc N) := h P hP tP (WeilDeligneTheory.frob_loc hφ).1
  have h1 := WeilDeligneTheory.frob_root hr hζ.pow_eq_one hφ
  have h2 : φ ζ = ζ := mem_Gal.1 m ζ (IntermediateField.subset_adjoin ℚ _ hζ.pow_eq_one)
  have hq : GaloisComparison.qq ⊥ P = t := AutomorphyLiftingStatement.card_bot tp hP tP
  rw [hq, h2] at h1
  have z0 : ζ ≠ 0 := hζ.ne_zero Np.ne_zero
  have h3 : ζ ^ (t - 1) = 1 := by
    have : ζ ^ (t - 1) * ζ = 1 * ζ := by
      rw [← pow_succ, Nat.sub_add_cancel tp.one_le, one_mul]
      exact h1.symm
    exact mul_right_cancel₀ z0 this
  exact ((Nat.modEq_iff_dvd' tp.one_le).2 (hζ.dvd_of_pow_eq_one _ h3)).symm

variable {p n : ℕ} [Fact p.Prime]

def ConjugatePlacesOfPair (F : Fld) (P₁ P₂ : Ideal Zb) : Set (Ideal Zb) := {P | ∃ g ∈ Gal (kp F), P = g • P₁ ∨ P = g • P₂}

lemma smul_mem_Dset {F : Fld} {P₁ P₂ P : Ideal Zb} (h : P ∈ ConjugatePlacesOfPair F P₁ P₂) {g : G} (hg : g ∈ Gal (kp F)) :
    g • P ∈ ConjugatePlacesOfPair F P₁ P₂ := by
  obtain ⟨x, hx, rfl | rfl⟩ := h
  · exact ⟨g * x, mul_mem hg hx, Or.inl (mul_smul _ _ _).symm⟩
  · exact ⟨g * x, mul_mem hg hx, Or.inr (mul_smul _ _ _).symm⟩

lemma left_mem_Dset {F : Fld} {P₁ P₂ : Ideal Zb} : P₁ ∈ ConjugatePlacesOfPair F P₁ P₂ := ⟨1, one_mem _, Or.inl (one_smul _ _).symm⟩
lemma right_mem_Dset {F : Fld} {P₁ P₂ : Ideal Zb} : P₂ ∈ ConjugatePlacesOfPair F P₁ P₂ := ⟨1, one_mem _, Or.inr (one_smul _ _).symm⟩

end InitialDataFieldChoice
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
namespace InitialDataFieldChoice
open PolarisedDeformation

lemma nat_mem {t : ℕ} {g : G} {P : Ideal Zb} : (t : Zb) ∈ g • P ↔ (t : Zb) ∈ P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_nat]

section
variable {n e : ℕ} {F E : Fld} [NumberField F] [IsCMField F] {φ₀ : Qb →+* ℂ}
  {r : ∀ (l : ℕ) [Fact l.Prime], (Ql l ≃+* ℂ) → Rep n (Ol l)} {H : Ideal Zb → Qb[X]} {Bad : Finset ℕ}
  {P₁ P₂ : Ideal Zb}

lemma nums (h : FontaineMazurCompatibleSystemHypotheses n e F E φ₀ r H Bad P₁ P₂) : e.Prime ∧ PrimeOrderBound n < e ∧ n + 1 ≤ e ∧ 3 ≤ e ∧ ¬ n ∣ e ∧ P₁.IsMaximal ∧
    P₂.IsMaximal ∧ e.Coprime (GaloisComparison.qq F P₁) ∧ e.Coprime (GaloisComparison.qq F P₂) ∧ orderOf (GaloisComparison.qq F P₁ : ZMod e) = n ∧
    orderOf (GaloisComparison.qq F P₂ : ZMod e) = n := by
  obtain ⟨Cty, hty⟩ := h.ty
  obtain ⟨l₀, hl₀, lp⟩ := Nat.exists_infinite_primes (Cty + 1)
  have : Fact l₀.Prime := ⟨lp⟩
  obtain ⟨ι₀⟩ : Nonempty (Ql l₀ ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l₀
  obtain ⟨⟨ep, hJ, -, m₁, -, -, -, c₁, o₁, -⟩, ⟨-, -, -, m₂, -, -, -, c₂, o₂, -⟩⟩ := hty l₀ ι₀ (by omega)
  have np := h.np
  have : Fact e.Prime := ⟨ep⟩
  have y0 : ((GaloisComparison.qq F P₁ : ℕ) : ZMod e) ≠ 0 := fun h0 =>
    (Nat.Prime.coprime_iff_not_dvd ep).1 c₁ ((ZMod.natCast_eq_zero_iff _ _).1 h0)
  have d := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one y0)
  rw [o₁] at d
  have e1 := Nat.le_of_dvd (Nat.sub_pos_of_lt ep.one_lt) d
  have e2 := ep.one_lt
  have hn := np.two_le
  have e3 : 23 ≤ PrimeOrderBound n := by
    have a : 23 ^ n ^ 2 ≤ PrimeOrderBound n := le_max_right _ _
    have b : 23 ≤ 23 ^ n ^ 2 := Nat.le_self_pow (by positivity) 23
    omega
  refine ⟨ep, hJ, by omega, by omega, fun dn => ?_, m₁, m₂, c₁, c₂, o₁, o₂⟩
  have := Nat.le_of_dvd ep.pos dn
  rcases (Nat.dvd_prime ep).1 dn with a | a <;> omega

end

end InitialDataFieldChoice
end DworkFamily
end
end
