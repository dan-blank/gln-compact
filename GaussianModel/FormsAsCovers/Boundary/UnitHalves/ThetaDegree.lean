import GaussianModel.FormsAsCovers.Boundary.UnitHalves.MeasureExtension

noncomputable section
namespace FormsAsCovers.Boundary.Half
open Grand Grand.Limit Grand.𝔸 Support Filter Topology Finset
variable {n D : ℕ} {P ι : Type} [Divisors P] {E : Type*} [Values E] {S : Support P n} (I : Degree S E) {c : P → Chain n} {w r : ℝ} {l : Multiset (P → ℝ)}

structure ClassesOn (l : Multiset (P → ℝ)) where
  A : Type
  [ring : CommRing A]
  cl : (P → ℝ) → A
  num : A →+ E
  num_prod {m : Multiset (P → ℝ)} : (∀ u ∈ m, S.IsDiv u) → num (m.map cl).prod = I.deg (m + l)
  ext {x y : A} : (∀ m : Multiset (P → ℝ), (∀ u ∈ m, S.IsDiv u) → num (x * (m.map cl).prod) = num (y * (m.map cl).prod)) → x = y

attribute [instance] ClassesOn.ring

open MvPolynomial in
instance : Nonempty (ClassesOn I l) := by
  classical
  let Φ : MvPolynomial (P → ℝ) ℝ →ₗ[ℝ] E := (basisMonomials _ ℝ).constr ℝ fun d => if ∀ u ∈ d.toMultiset, S.IsDiv u then I.deg (d.toMultiset + l) else 0
  have mon (m : Multiset (P → ℝ)) : (m.map X).prod = basisMonomials _ ℝ m.toFinsupp := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons u m ih => rw [Multiset.map_cons, Multiset.prod_cons, ih, ← Multiset.singleton_add, map_add]; simp [X]
  have val (m : Multiset (P → ℝ)) : Φ (m.map X).prod = if ∀ u ∈ m, S.IsDiv u then I.deg (m + l) else 0 := by
    rw [mon, Module.Basis.constr_basis, Multiset.toFinsupp_toMultiset]
  let J : Ideal (MvPolynomial (P → ℝ) ℝ) := ⟨⟨⟨{x | ∀ y, Φ (x * y) = 0}, fun a b y => by rw [add_mul, map_add, a, b, add_zero]⟩, by simp⟩,
    fun z x a y => by rw [smul_eq_mul, mul_comm z, mul_assoc, a]⟩
  have prod (m : Multiset (P → ℝ)) : (m.map fun u => Ideal.Quotient.mk J (X u)).prod = Ideal.Quotient.mk J (m.map X).prod := by
    rw [map_multiset_prod, Multiset.map_map]; rfl
  refine ⟨_ ⧸ J, fun u => Ideal.Quotient.mk J (X u), QuotientAddGroup.lift J.toAddSubgroup Φ.toAddMonoidHom fun x a => by simpa using a 1,
    fun {m} d => by rw [prod]; exact (val m).trans (ite_eq_left d), ?_⟩
  rintro ⟨x⟩ ⟨y⟩ e
  have : Φ ∘ₗ .mulLeft ℝ x = Φ ∘ₗ .mulLeft ℝ y := (basisMonomials _ ℝ).ext <| Multiset.toFinsupp.surjective.forall.2 fun m => by
    rw [← mon]
    by_cases d : ∀ u ∈ m, S.IsDiv u
    · have := e m d
      rwa [prod] at this
    have : Φ ∘ₗ .mulRight ℝ (m.map X).prod = 0 := (basisMonomials _ ℝ).ext <| Multiset.toFinsupp.surjective.forall.2 fun k => by
      rw [← mon, LinearMap.comp_apply, LinearMap.mulRight_apply, ← Multiset.prod_add, ← Multiset.map_add, val]
      exact ite_eq_right fun h => d fun u x => h u (by simp [x])
    exact congr($this x).trans congr($this y).symm
  exact Ideal.Quotient.eq.2 fun z => by rw [sub_mul, map_sub]; exact sub_eq_zero.2 congr($this z)

variable [HasField n] (h : Leg S c w)
include h

end FormsAsCovers.Boundary.Half
