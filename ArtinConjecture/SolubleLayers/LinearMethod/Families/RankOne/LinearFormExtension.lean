import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Specialisation
import ForMathlib.Compatibility.MemLp
noncomputable section
namespace ArtinSoluble.L.Fam.Retract
open IsLocalRing Iwasawa

theorem term_sub {R : Type} [CommRing R] {I : Ideal R} {T : R} (a b : R) (i j : ℕ) :
    algebraMap R _ a * Bdry.inv I T ^ i - algebraMap R _ b * Bdry.inv I T ^ j = algebraMap R _ (T ^ j * a - T ^ i * b) * Bdry.inv I T ^ (i + j) := by
  simp only [map_sub, map_mul, map_pow]
  linear_combination algebraMap R _ b * Bdry.inv I T ^ j * pow_mul_pow_eq_one i (Bdry.T_mul_inv I T) -
    algebraMap R _ a * Bdry.inv I T ^ i * pow_mul_pow_eq_one j (Bdry.T_mul_inv I T)

theorem term_mul {R : Type} [CommRing R] {I : Ideal R} {T a b : R} {i j : ℕ} {J : Ideal (Bdry I T)} {x y}
    (h : x - algebraMap R _ a * Bdry.inv I T ^ i ∈ J) (k : y - algebraMap R _ b * Bdry.inv I T ^ j ∈ J) :
    x * y - algebraMap R _ (a * b) * Bdry.inv I T ^ (i + j) ∈ J := by
  rw [map_mul, pow_add, mul_mul_mul_comm]; exact J.mul_sub_mul_mem h k

theorem close {R : Type} [CommRing R] {J : Ideal R} {x y z : R} (h : x - y ∈ J) (k : x - z ∈ J) : y - z ∈ J := by
  simpa using sub_mem k h

theorem close' {R : Type} [CommRing R] {J : Ideal R} {x y z : R} (h : x - y ∈ J) (k : y - z ∈ J) : x - z ∈ J := by
  simpa using add_mem h k

variable {p : ℕ} [Fact p.Prime] {G A A' : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [CommRing A'] [IsLocalRing A'] [IsNoetherianRing A'] [PComplete p A']
  {E : Edge p G} {f : A →+* A'} [IsLocalHom f] {r : A' →+ A} {x' : E.𝔸 A'} {x y : E.𝔸 A}

variable (f r) in
structure IsResidualRetraction : Prop where
  lin : ∀ a b, r (f a * b) = a * r b
  res : ∀ b, residue A' (f (r b)) = residue A' b
  rad : maximalIdeal A' ≤ ((maximalIdeal A).map f).radical

theorem exists_is [IsDomain A] [IsDomain A'] [IsPrincipalIdealRing A] (inj : Function.Injective f) {ι : Type} [Fintype ι] (s : ι → A')
    (gen : ∀ x, ∃ w : ι → A, ∑ i, f (w i) * s i = x) (res : ∀ b, ∃ a, ¬ IsUnit (b - f a)) : ∃ r, IsResidualRetraction f r := by
  let _ := f.toAlgebra
  have : FaithfulSMul A A' := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  have : Module.Finite A A' := .of_surjective (Fintype.linearCombination A s) gen
  obtain ⟨r, e⟩ := Module.projective_lifting_property (Algebra.linearMap A (A' ⧸ maximalIdeal A')) (Ideal.Quotient.mkₐ A _).toLinearMap
    (Ideal.Quotient.mk_surjective.forall.2 fun b => (res b).imp fun a h => (Ideal.Quotient.eq.2 h).symm)
  refine ⟨r.toAddMonoidHom, r.map_smul, DFunLike.congr_fun e, ?_⟩
  rw [Ideal.radical_eq_sInf]
  exact le_sInf fun P ⟨l, k⟩ => (eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := A) P
    (isMaximal_iff A |>.2 ((maximalIdeal.isMaximal A).eq_of_le (k.comap f).ne_top (Ideal.map_le_iff_le_comap.1 l)).symm))).ge

variable (E r) in
def LinearFormMapsTo (x' : E.𝔸 A') (x : E.𝔸 A) : Prop := ∀ k : ℕ, ∃ (a : Iwasawa A' G) (i : ℕ),
  x' - algebraMap _ _ a * Bdry.inv _ _ ^ i ∈ E.𝕀 A' ^ k ∧ x - algebraMap _ _ (mapAdd G r a) * Bdry.inv _ _ ^ i ∈ E.𝕀 A ^ k

namespace IsResidualRetraction
variable (h : IsResidualRetraction f r)
include h

variable (E) in
theorem cont : ∃ e > 0, ∀ (k i j : ℕ) (a b : Iwasawa A' G), algebraMap _ _ a * Bdry.inv _ _ ^ i - algebraMap _ _ b * Bdry.inv _ _ ^ j ∈ E.𝕀 A' ^ (e * k) →
    algebraMap _ _ (mapAdd G r a) * Bdry.inv _ _ ^ i - algebraMap _ _ (mapAdd G r b) * Bdry.inv _ _ ^ j ∈ E.𝕀 A ^ k := by
  obtain ⟨e, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := E.I A') (J := (E.I A).map (mapCoeff G f)) (E.I_le
    (fun a m => (h.rad m).imp fun n k => map_pow (algebraMap A' (Iwasawa A' G)) a n ▸
      (Ideal.map_le_iff_le_comap (K := ((E.I A).map (mapCoeff G f)).comap (algebraMap A' _))).2
        (fun a m => by simpa using Ideal.mem_map_of_mem (mapCoeff G f) (E.algebraMap_mem_I m)) k)
    fun d x y => Ideal.le_radical (by simpa using Ideal.mem_map_of_mem (mapCoeff G f) (E.of_sub_one_mem_I A x y))) (IsNoetherian.noetherian _)
  have mul := mapAdd_mapCoeff_mul (G := G) f r h.lin
  have mem : ∀ J : Ideal (Iwasawa A G), ∀ b ∈ J.map (mapCoeff G f), ∀ c, mapAdd G r (b * c) ∈ J := fun J b m => by
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ a b c => by rw [add_mul, map_add]; exact add_mem (a c) (b c))
      (fun a x _ h c => by rw [smul_eq_mul, mul_comm a, mul_assoc]; exact h _) m
    rintro _ ⟨a, m, rfl⟩ c; rw [mul]; exact J.mul_mem_right _ m
  refine ⟨e + 1, e.succ_pos, fun k i j a b m => ?_⟩
  rw [term_sub, Bdry.term_mem_iff] at m ⊢
  rw [pow_mul] at m
  have := mem (E.I A ^ k) _ ((Ideal.map_pow _ _ k).ge (Ideal.pow_right_mono ((Ideal.pow_le_pow_right e.le_succ).trans le) k m)) 1
  rwa [mul_one, map_sub, ← E.mapCoeff_T f, ← map_pow, ← map_pow, mul, mul] at this

theorem unique (s : LinearFormMapsTo E r x' x) (t : LinearFormMapsTo E r x' y) : x = y := by
  obtain ⟨e, e0, c⟩ := h.cont E
  refine (IsHausdorff.eq_iff_smodEq (I := E.𝕀 A)).2 fun k => ?_
  obtain ⟨a, i, s, s'⟩ := s (e * k)
  obtain ⟨b, j, t, t'⟩ := t (e * k)
  have le := Ideal.pow_le_pow_right (I := E.𝕀 A) (Nat.le_mul_of_pos_left k e0)
  rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem]
  exact close' (close' (le s') (c _ _ _ _ _ (close s t))) (sub_mem_comm_iff.1 (le t'))

theorem mul (t : LinearFormMapsTo E r x' x) (y) : LinearFormMapsTo E r (E.spec f y * x') (y * x) := fun k => by
  obtain ⟨a, i, u, v⟩ := t k
  obtain ⟨b, j, m⟩ := Bdry.approx y k
  have m' := (E.extends_spec f).mem_pow m
  rw [map_sub, E.spec_term] at m'
  exact ⟨_, _, term_mul m' u, by rw [mapAdd_mapCoeff_mul f r h.lin]; exact term_mul m v⟩

end IsResidualRetraction
end ArtinSoluble.L.Fam.Retract
