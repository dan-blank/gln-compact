import Functoriality.SmallRank.GaloisRepresentations.Automorphy.AutomorphicInduction
import Functoriality.SmallRank.Statements.AutomorphicRepresentations.PadicHodgeTheory
import Functoriality.SmallRank.GaloisRepresentations.Basics.SatakeClasses
import Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
import Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.SymmetricSquarePoles
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {k k' : Fld} [NumberField k] [NumberField k'] {n m d : ℕ}
theorem cont_of {χ : Gal k →* ℂˣ} {N : Fld} (hN : ∀ g : Gal k, (g : G) ∈ Gal N → χ g = 1)
    [FiniteDimensional ℚ N] : Continuous χ :=
  continuous_of_continuousAt_one χ (continuousAt_const.congr (f := fun _ => 1) (by
    filter_upwards [((isOpen_Gal N).preimage continuous_subtype_val).mem_nhds (one_mem (Gal N))] with g hg
    exact (hN g hg).symm))
variable (W : WeilGroupTheorems) (B : Bas) (G' : GlobalGLTheorems)
include B G'
include W
omit B G' in
theorem artinCharacter_local_reciprocity {χ : Gal k →* ℂˣ} {η : Hecke k} (c : Continuous χ) (a : IsArt χ η) {P} (hP)
    (w : (ptk k P hP).W) : η.χ (localIdeleEmbedding₂ _ (weilReciprocityMap (ptk k P hP) w)) = χ ⟨w, ((weil.le _).2 w.2).2⟩ := by
  rw [a]
  exact (W.hecke.spec k _ χ c).2.2.2 _ P hP (ptk k P hP).ov w _ _ rfl
    ⟨rfl, ev_update_self _ _ _, fun w hw => ev_update_ne hw _ _⟩
omit W B G' in
theorem CycExt.pw {s σ η} (C : CycExt k k' d s σ η) : ∀ g ∈ Gal k, g ^ d ∈ Gal k' := fun g hg => by
  obtain ⟨ξ, h, -⟩ := C.hom
  refine (h (⟨g, hg⟩ ^ d)).1 ?_
  rw [map_pow, ← ofAdd_toAdd (ξ _), ← ofAdd_nsmul]; simp
omit W B G' in
theorem CycExt.tr {s σ η} (C : CycExt k k' d s σ η) {a} (ha : a ∈ Gal k) : GaloisRepresentationBasics.Tr a k' k' := by
  obtain ⟨ξ, h, -⟩ := C.hom
  have key : ∀ a ∈ Gal k, ∀ g ∈ Gal k', a * g * a⁻¹ ∈ Gal k' := fun a ha g hg =>
    (h ⟨_, mul_mem (mul_mem ha (gal_anti C.le hg)) (inv_mem ha)⟩).1 (by
      rw [show (⟨a * g * a⁻¹, _⟩ : Gal k) = ⟨a, ha⟩ * ⟨g, gal_anti C.le hg⟩ * ⟨a, ha⟩⁻¹ from Subtype.ext rfl, map_mul, map_mul, (h ⟨g, gal_anti C.le hg⟩).2 hg, map_inv, mul_one, mul_inv_cancel])
  exact fun g => ⟨key a ha g, fun c => by simpa [mul_assoc] using key _ (inv_mem ha) _ c⟩
end AutomorphicRepresentationsGL.SymmetricSquarePoles
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.SymmetricSquarePoles
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
def Q (d : ℕ) (T : Multiset ℂ) : Prop := (∀ a ∈ T, a ^ 2 = 1) ∨ (Rot d T ∧ ∀ a ∈ T, (a ^ d) ^ 2 = 1)
theorem inv_sq {a : ℂ} (h : a ^ 2 = 1) : a⁻¹ = a := inv_eq_of_mul_eq_one_left (by rw [← h, pow_two])
theorem Q.inv {d T} (hd : 0 < d) (h : Q d T) : T.map (·⁻¹) = T := by
  rcases h with h | ⟨r, h⟩
  · exact (Multiset.map_congr rfl fun a ha => inv_sq (h a ha)).trans T.map_id'
  have h0 : 0 ∉ T := fun c => by simpa [hd.ne'] using h 0 c
  refine rot_uniq hd (fun ζ hζ => ?_) r (by simpa using h0) h0 ?_
  · conv_rhs => rw [← r ζ⁻¹ (by simp [hζ])]
    simp [mul_comm]
  · rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun a ha => (inv_pow a d).trans (inv_sq (h a ha))
theorem Q.tw {d T} (h : Q d T) {z : ℂ} (hz : z ^ 2 = 1) : Q d (T.map (· * z)) := by
  refine h.imp (fun h => ?_) fun ⟨r, h⟩ => ⟨fun ζ hζ => ?_, ?_⟩
  · exact Multiset.forall_mem_map_iff.2 fun a ha => by rw [mul_pow, h a ha, hz, mul_one]
  · conv_rhs => rw [← r ζ hζ]
    simp [mul_right_comm]
  · exact Multiset.forall_mem_map_iff.2 fun a ha => by
      rw [mul_pow, mul_pow, h a ha, pow_right_comm z d, hz, one_pow, mul_one]
theorem Q.tr {d T} (hd : d.Prime) (h2 : d ≠ 2) (h : Q d T) (k : ℕ) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ T.card ∧ DirichletSeriesPositivity.trPow T (2 * k) = x := by
  have one : (∀ a ∈ T, a ^ (2 * k) = 1) → ∃ x : ℝ, 0 ≤ x ∧ x ≤ T.card ∧ DirichletSeriesPositivity.trPow T (2 * k) = x := fun h =>
    ⟨T.card, by positivity, le_rfl, by rw [DirichletSeriesPositivity.trPow, Multiset.map_congr rfl h]; simp⟩
  rcases h with h | ⟨r, h⟩
  · exact one fun a ha => by rw [pow_mul, h a ha, one_pow]
  by_cases c : d ∣ k
  · obtain ⟨j, rfl⟩ := c
    exact one fun a ha => by rw [← mul_assoc, mul_comm 2, pow_mul, pow_mul, h a ha, one_pow]
  refine ⟨0, le_rfl, by positivity, ?_⟩
  have p := Complex.isPrimitiveRoot_exp d hd.ne_zero
  have e := congrArg (DirichletSeriesPositivity.trPow · (2 * k)) (r _ p.pow_eq_one)
  simp only [DirichletSeriesPositivity.trPow, Multiset.map_map, Function.comp_def, mul_pow, Multiset.sum_map_mul_right] at e
  by_contra c'
  have := (p.pow_eq_one_iff_dvd _).1 ((mul_eq_left₀ c').1 e)
  exact ((Nat.Prime.dvd_mul hd).1 this).elim (fun c => h2 ((Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).1 c)) c
end AutomorphicRepresentationsGL.SymmetricSquarePoles
end
end
