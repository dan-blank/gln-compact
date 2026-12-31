import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.AlmostAllPlaces.MultiplicationTable

noncomputable section

universe u

namespace PadicSections
namespace V

open B

theorem satisfiesMulTable_map {R R' S : Type*} [CommRing R] [CommRing R'] [CommRing S] (f : R →+* R')
    (g : R' →+* S) {m : ℕ} {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R} {x : S}
    {om : Fin (m + 1) → S} (h : SatisfiesMulTable (g.comp f) c x om) :
    SatisfiesMulTable g (fun i j k => (c i j k).map f) x om := by
  refine ⟨h.1, fun i j => ?_⟩
  rw [h.2 i j]
  simp only [Polynomial.eval₂_map]

theorem map_mulTableEval {R S S' : Type*} [CommRing R] [CommRing S] [CommRing S'] (φ : R →+* S)
    (h : S →+* S') {m : ℕ} (x : S) (om : Fin (m + 1) → S) (p : ℕ × Fin (m + 1) →₀ R) :
    h (MulTableEval φ x om p) = MulTableEval (h.comp φ) (h x) (fun i => h (om i)) p := by
  unfold MulTableEval
  rw [map_finsuppSum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [map_mul, map_pow]

theorem mulTableEval_comp {R R' S : Type*} [CommRing R] [CommRing R'] [CommRing S] (f : R →+* R')
    (g : R' →+* S) {m : ℕ} (x : S) (om : Fin (m + 1) → S) (p : ℕ × Fin (m + 1) →₀ R) :
    MulTableEval (g.comp f) x om p = MulTableEval g x om (p.mapRange f f.map_zero) := by
  unfold MulTableEval
  rw [Finsupp.sum_mapRange_index]
  · rfl
  · intro a; simp

theorem mulTableDegreeCondition_map {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S] (f : R →+* S)
    {m : ℕ} {d : Fin (m + 1) → ℕ} {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R}
    (h : MulTableDegreeCondition m d c) : MulTableDegreeCondition m d (fun i j k => (c i j k).map f) := by
  obtain ⟨h0, hmod, hle, hlead⟩ := h
  refine ⟨h0, hmod, fun i j k hne => ?_, fun i j => ?_⟩
  · dsimp only at hne ⊢
    have hc : c i j k ≠ 0 := fun h => hne (by rw [h, Polynomial.map_zero])
    exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Polynomial.natDegree_map_le)) _)
      (hle i j k hc)
  · dsimp only
    obtain ⟨hu, he⟩ := hlead i j
    have hne : f (c i j (i + j)).leadingCoeff ≠ 0 := (hu.map f).ne_zero
    refine ⟨?_, ?_⟩
    · rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero f hne]
      exact hu.map f
    · rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero f hne]
      exact he


theorem frac_indep {K : Type*} [Field K] {m : ℕ}
    {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K} [IsDomain (MulTableRing K m c)]
    (h : LinearIndependent K (MulTableMonomial K m c)) :
    LinearIndependent K (fun a : ℕ × Fin (m + 1) =>
      MulTableGenericPoint K m c none ^ a.1 * MulTableGenericPoint K m c (some a.2)) := by
  have := h.map' (IsScalarTower.toAlgHom K (MulTableRing K m c)
    (FractionRing (MulTableRing K m c))).toLinearMap
    (LinearMap.ker_eq_bot.2 (IsFractionRing.injective _ _))
  convert this using 1 <;> try rfl
  funext a
  simp [MulTableGenericPoint, MulTableMonomial, map_mul, map_pow]


theorem frac_rel {K : Type*} [Field K] {m : ℕ}
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K) :
    SatisfiesMulTable (algebraMap K (FractionRing (MulTableRing K m c))) c (MulTableGenericPoint K m c none)
      (fun i => MulTableGenericPoint K m c (some i)) := by
  set π : MvPolynomial (MulTableVar m) K →+* FractionRing (MulTableRing K m c) :=
    (algebraMap (MulTableRing K m c) _).comp (Ideal.Quotient.mk (MulTableRelations K m c)) with hπ
  have hz : ∀ p ∈ MulTableRelations K m c, π p = 0 := fun p hp => by
    simp only [hπ, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hp, map_zero]
  have hC : π.comp MvPolynomial.C = algebraMap K (FractionRing (MulTableRing K m c)) := by
    ext a
    simp only [hπ, RingHom.comp_apply]
    rw [IsScalarTower.algebraMap_apply K (MulTableRing K m c)]
    rfl
  have hpt : ∀ v, MulTableGenericPoint K m c v = π (MvPolynomial.X v) := fun v => rfl
  refine ⟨?_, fun i j => ?_⟩
  · have := hz _ (Ideal.subset_span (Set.mem_insert _ _))
    rw [map_sub, map_one, sub_eq_zero] at this
    exact this
  · have := hz _ (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩))
    rw [map_sub, sub_eq_zero, map_mul, map_sum] at this
    simp only [hpt]
    rw [this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Polynomial.hom_eval₂, hC]

theorem frac_gen {K : Type*} [Field K] {m : ℕ}
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K) [IsDomain (MulTableRing K m c)] :
    IntermediateField.adjoin K (insert (MulTableGenericPoint K m c none)
      (Set.range fun i => MulTableGenericPoint K m c (some i))) = ⊤ := by
  set K' := IntermediateField.adjoin K (insert (MulTableGenericPoint K m c none)
    (Set.range fun i => MulTableGenericPoint K m c (some i))) with hK'
  have hv : ∀ v, MulTableGenericPoint K m c v ∈ K' := by
    intro v
    rcases v with _ | i
    · exact IntermediateField.subset_adjoin K _ (Set.mem_insert _ _)
    · exact IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have hq : ∀ q : MulTableRing K m c,
      algebraMap (MulTableRing K m c) (FractionRing (MulTableRing K m c)) q ∈ K' := by
    intro q
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [show Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.C a) =
        algebraMap K (MulTableRing K m c) a from rfl, ← IsScalarTower.algebraMap_apply]
      exact IntermediateField.algebraMap_mem _ _
    | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
    | mul_X p v hp => rw [map_mul, map_mul]; exact mul_mem hp (hv v)
  rw [eq_top_iff]
  intro z _
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := MulTableRing K m c) z
  exact div_mem (hq a) (hq b)

end V
end PadicSections
