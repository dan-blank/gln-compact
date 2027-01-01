import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmallSetStatements
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.ConjugateOnInvariants
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.PointsOnLines

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open Classical
open Polynomial in
theorem exists_conj_of_eqOn_invariants {G R E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [CommRing R] [Field E] [CharZero E]
    (a : G → R →+* R) (am : ∀ s u x, a s (a u x) = a (s * u) x) (a1 : ∀ x, a 1 x = x) (op : ∀ x, IsOpen {s | a s x = x})
    (φ ψ : R →+* E) (h : ∀ x, (∀ s, a s x = x) → ψ x = φ x) : ∃ s, ∀ x, ψ x = φ (a s x) := by
  have lc : ∀ x, IsLocallyConstant fun s => a s x := fun x => (IsLocallyConstant.iff_exists_open _).2 fun s =>
    ⟨(fun u => s⁻¹ * u) ⁻¹' {s | a s x = x}, (op x).preimage (continuous_const.mul continuous_id), by simp [a1], fun u o => by
      have o : a (s⁻¹ * u) x = x := o
      conv_rhs => rw [← o, am, mul_inv_cancel_left]⟩
  have fin : ∀ x : R, (Set.range fun s => a s x).Finite := fun x => (lc x).range_finite
  let Z : R → Set G := fun x => {s | ψ x = φ (a s x)}
  have ne : ∀ x, (Z x).Nonempty := fun x => by
    let P : R[X] := ∏ y ∈ (fin x).toFinset, (X - C y)
    have st : ∀ s, ∀ y ∈ (fin x).toFinset, a s y ∈ (fin x).toFinset := fun s y m => by
      rw [Set.Finite.mem_toFinset] at m ⊢
      obtain ⟨u, rfl⟩ := m; exact ⟨s * u, (am ..).symm⟩
    have inv : ∀ s, P.map (a s) = P := fun s => by
      simp only [P, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
      exact Finset.prod_nbij' (a s) (a s⁻¹) (st s) (st s⁻¹) (fun y _ => by rw [am, inv_mul_cancel, a1]) (fun y _ => by rw [am, mul_inv_cancel, a1]) fun _ _ => rfl
    have e : P.map ψ = P.map φ := by
      ext i
      rw [coeff_map, coeff_map]
      refine h _ fun s => ?_
      have := congrArg (fun Q : R[X] => Q.coeff i) (inv s)
      simp only [coeff_map] at this
      exact this
    have e := congrArg (eval (ψ x)) e
    simp only [P, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, eval_prod, eval_sub, eval_X, eval_C] at e
    rw [Finset.prod_eq_zero (f := fun y => ψ x - ψ y) (i := x) ((fin x).mem_toFinset.2 ⟨1, a1 x⟩) (sub_self _)] at e
    obtain ⟨y, m, e⟩ := Finset.prod_eq_zero_iff.1 e.symm
    obtain ⟨s, rfl⟩ := (fin x).mem_toFinset.1 m
    exact ⟨s, sub_eq_zero.1 e⟩
  have cl : ∀ x, IsClosed (Z x) := fun x => ⟨lc x {y | ψ x = φ y}ᶜ⟩
  have di : Directed (· ⊇ ·) Z := fun x y => by
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (Set.infinite_range_of_injective (Nat.cast_injective (R := E))).exists_notMem_finite
      ((fin x).image2 (fun u v => -(ψ x - φ u) / (ψ y - φ v)) (fin y))
    have k : ∀ s ∈ Z (x + n * y), s ∈ Z x ∧ s ∈ Z y := fun s m => by
      have m : ψ (x + n * y) = φ (a s (x + n * y)) := m
      simp only [map_add, map_mul, map_natCast] at m
      have o : ψ y = φ (a s y) := by
        by_contra o
        refine hn ⟨_, ⟨s, rfl⟩, _, ⟨s, rfl⟩, ?_⟩
        simp only
        rw [div_eq_iff (sub_ne_zero.2 o)]; linear_combination -m
      rw [o] at m
      exact ⟨add_right_cancel m, o⟩
    exact ⟨x + n * y, fun s m => (k s m).1, fun s m => (k s m).2⟩
  obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Z di ne (fun x => (cl x).isCompact) cl
  exact ⟨s, fun x => Set.mem_iInter.1 hs x⟩
theorem exists_ringHom_extend_of_isAlgebraic₃ {A B L : Type} [CommRing A] [CommRing B] [IsDomain B] [Field L] [IsAlgClosed L] [Algebra A B] [Algebra.IsAlgebraic A B]
    (hf : Function.Injective (algebraMap A B)) (x : A →+* L) (hx : Function.Injective x) : ∃ y : B →+* L, ∀ a, y (algebraMap A B a) = x a := by
  let _ := x.toAlgebra
  have := hf.isDomain
  have := (faithfulSMul_iff_algebraMap_injective A B).2 hf
  have := (faithfulSMul_iff_algebraMap_injective A L).2 hx
  let y : B →ₐ[A] L := IsAlgClosed.lift
  exact ⟨y, y.commutes⟩
theorem exists_ringHom_extend_of_isIntegral₂ {A B L : Type} [CommRing A] [CommRing B] [Field L] [IsAlgClosed L] (f : A →+* B) (hf : Function.Injective f) (hi : f.IsIntegral) (x : A →+* L) :
    ∃ y : B →+* L, ∀ a, y (f a) = x a := by
  let _ := f.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hi⟩
  have : (RingHom.ker x).IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, -, hQ, hc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := B) (RingHom.ker x) ⊥ fun a ha => by
    have : a = 0 := hf (ha.trans (map_zero f).symm)
    simp [this]
  have : Q.LiesOver (RingHom.ker x) := ⟨hc.symm⟩
  have : Algebra.IsIntegral (A ⧸ RingHom.ker x) (B ⧸ Q) := Algebra.IsIntegral.tower_top A
  have : Algebra.IsAlgebraic (A ⧸ RingHom.ker x) (B ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  obtain ⟨y, hy⟩ := exists_ringHom_extend_of_isAlgebraic₃ (A := A ⧸ RingHom.ker x) (B := B ⧸ Q) (FaithfulSMul.algebraMap_injective _ _) x.kerLift x.kerLift_injective
  exact ⟨y.comp (Ideal.Quotient.mk Q), fun a => hy (Ideal.Quotient.mk _ a)⟩
open ProPGrothendieck.SurfaceActionLimitTower.M MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin
variable {K N L Ω : Type} [Field K] [Field N] [Algebra K N] [Field L] [Field Ω] [Algebra L Ω] {d : ℕ} {t : Fin d → N} {T : Fin d → Ω}
variable [IsAlgClosed L] [CharZero L] [IsAlgClosed Ω]
end ProPGrothendieck.OpenSubgroupCriterionThirdCase
