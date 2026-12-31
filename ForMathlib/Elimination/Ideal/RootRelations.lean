import ForMathlib.Elimination.Specialization.BoundedGenericPoints

open MvPolynomial Set

namespace Size

variable {k R ι κ : Type*} [Field k] [CommRing R] [IsDomain R] [Algebra k R] [Fintype ι]
  {σ : GrowthScale} {s n : ℕ} {S : Set k} {w : ι → R} (card : Fintype.card ι ≤ σ.dim s)

include card in
theorem exists_small_irreducible_relation {e : Option κ ≃ ι}
    (free : AlgebraicIndependent k (w ∘ e ∘ some))
    (small : w (e none) ∈ smallRoots (σ s) (algebraMap k R '' S ∪ range (w ∘ e ∘ some))) :
    ∃ Q : MvPolynomial ι k, Irreducible Q ∧ Q.totalDegree ≤ σ s ∧
      (∀ m, Q.coeff m ∈ factorCoeffs (σ (s + 5)) S) ∧ ∀ P, aeval w P = 0 ↔ Q ∣ P := by
  have others : range (w ∘ e ∘ some) ⊆ w '' {e none}ᶜ :=
    range_subset_iff.2 fun j ↦ ⟨e j, by simp, rfl⟩
  obtain ⟨P, hP, ne, root⟩ : ∃ P ∈ smallPolysOver (σ s) S ι, P ≠ 0 ∧ aeval w P = 0 :=
    hasSmallRelation_iff_exists_aeval_eq_zero.1
      (.of_mem_smallRoots (smallRoots_mono le_rfl (by gcongr) small))
  obtain ⟨Q, zero, prime⟩ :=
    (RingHom.ker_isPrime (aeval w)).exists_mem_prime_of_ne_bot fun bot ↦ ne (bot.le root)
  have minimal : ∀ P, aeval w P = 0 ↔ Q ∣ P := free.aeval_eq_zero_iff_dvd prime.irreducible zero
  obtain ⟨c, c_ne, degree, multiple⟩ :=
    exists_smul_coeff_mem_factorCoeffs card hP ne ((minimal P).1 root)
  have associated : Associated Q (c • Q) :=
    smul_eq_C_mul Q c ▸ associated_unit_mul_right _ _ (c_ne.isUnit.map C)
  exact ⟨c • Q, associated.irreducible prime.irreducible, degree, multiple,
    fun P ↦ (minimal P).trans associated.dvd_iff_dvd_left⟩

variable [CharZero k] [Fintype κ] {u : κ → R} (hu : AlgebraicIndependent k u)
include hu

variable (few : Fintype.card κ ≤ σ.dim s)
include few

end Size
