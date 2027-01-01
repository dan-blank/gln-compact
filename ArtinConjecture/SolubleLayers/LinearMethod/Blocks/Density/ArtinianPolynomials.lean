import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.HolomorphicPolynomials
import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Sections
import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.UniversalCharacter
import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VectorBundleRank
open Filter Topology Function
noncomputable section
namespace ArtinSoluble.L.Blk.Red
open Chars
variable {p : ℕ} [Fact p.Prime] {C A G V X : Type} [Fintype V]
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G]
variable [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  [NormedAlgebra C A] [IsScalarTower (PadicAlgCl p) C A] [IsLocalRing A] [FiniteDimensional C A]
open IsLocalRing

variable (p) in
include p in
theorem cont (l : A →ₗ[C] C) : Continuous l :=
  let _ : NontriviallyNormedField C := ⟨let ⟨x, h⟩ := NormedField.exists_one_lt_norm (PadicAlgCl p); ⟨algebraMap _ C x, by rwa [norm_algebraMap']⟩⟩
  l.continuous_of_finiteDimensional

variable (C A) in
theorem exists_res : ∃ f : A →ₐ[C] C, ∀ a, IsUnit a ↔ f a ≠ 0 := by
  have : Module.Finite C (ResidueField A) := .of_surjective (IsScalarTower.toAlgHom C A _).toLinearMap residue_surjective
  exact ⟨IsAlgClosed.lift.comp (IsScalarTower.toAlgHom C A (ResidueField A)), fun a => by simp⟩

variable (C) in
include C in
theorem eval_sub_mem {I : Ideal A} {f : Polynomial A} (h : ∀ t, f.eval t ∈ I) {t} (m : t ∈ maximalIdeal A) :
    f.eval t - f.eval 0 ∈ maximalIdeal A * I := by
  have this k : f.coeff k ∈ I.restrictScalars C := by
    by_contra o
    obtain ⟨l, ne, le⟩ := Submodule.exists_le_ker_of_notMem o
    have : ∑ k ∈ f.support, Polynomial.monomial k (l (f.coeff k)) = 0 := Polynomial.funext fun t => by
      rw [Polynomial.eval_zero, ← LinearMap.mem_ker.1 (le (h (t • 1))), Polynomial.eval_finsetSum, f.eval_eq_sum]
      simp [Polynomial.sum, smul_pow, mul_comm]
    have := congrArg (·.coeff k) this
    simp [Polynomial.coeff_monomial, ne] at this; simp [this] at ne
  rw [show f.eval t - f.eval 0 = t * f.divX.eval t by conv_lhs => rw [← f.X_mul_divX_add]; simp [-Polynomial.X_mul_divX_add], Polynomial.eval_eq_sum]
  exact Ideal.mul_mem_mul m (sum_mem fun k _ => I.mul_mem_right _ (f.coeff_divX ▸ this _))

variable {M : Submonoid (X → C)} {U : Set X} (hp : p ≠ 2)

section
variable {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K]

theorem avoids_of {f : A →+* C} (hf : ∀ a, IsUnit a ↔ f a ≠ 0) (l : IsLin p f) {δ : Kˣ →ₜ* Aˣ} {η κ} (h : Spec f δ η) (o : Avoids η κ) : Avoids δ κ :=
  avoids_iff.2 ((avoids_iff.1 o).imp fun u k => by rw [hf, map_sub, h.eq, l]; exact k.ne_zero)

end

variable {K : V → PField p} [∀ a, FiniteDimensional ℚ_[p] (K a)] [∀ a, HasQuad (K a)]

section
variable {δ : ∀ a, X → (K a)ˣ →ₜ* Aˣ} {P : ∀ x, (∀ a, H (δ a x)) → A}

theorem poly_smul {g : X → C} (hg : UnifLim M U g) (h : IsPoly M U δ P) : IsPoly M U δ fun x v => g x • P x v := by
  simpa [Algebra.smul_def] using (IsPoly.const (hg.map (algebraMapCLM C A))).mul h

include hp in
theorem poly_sub_mem (h : IsPoly M U δ P) {x} (o : ∀ a, Off (δ a x)) {I : Ideal A} (hI : ∀ v, P x v ∈ I) {f : A →+* C} (l : IsLin p f)
    {η : ∀ a, (K a)ˣ →ₜ* Cˣ} (s : ∀ a, Spec f (δ a x) (η a)) {v w : ∀ a, H (δ a x)} (e : ∀ a, (s a).map (v a) = (s a).map (w a)) :
    P x v - P x w ∈ maximalIdeal A * I := by
  classical
  let N : AddSubmonoid (∀ a, H (δ a x)) := ⟨⟨{z | ∀ w, P x (z + w) - P x w ∈ maximalIdeal A * I},
    fun {a b} h k w => by simpa [add_assoc] using add_mem (h (b + w)) (k w)⟩, by simp⟩
  have H {t} (m : f t = 0) (z : ∀ a, H (δ a x)) : t • z ∈ N := fun w => by
    obtain ⟨q, e⟩ : ∃ q : Polynomial A, ∀ t, q.eval t = P x (t • z + w) := by
      clear hI N
      induction h with
      | const => exact ⟨.C _, fun _ => Polynomial.eval_C⟩
      | @form a L => exact ⟨.C (L x (z a)) * .X + .C (L x (w a)), fun t => by simp [mul_comm t]⟩
      | add _ _ a b => exact ⟨a.choose + b.choose, by simp [a.choose_spec, b.choose_spec]⟩
      | mul _ _ a b => exact ⟨a.choose * b.choose, by simp [a.choose_spec, b.choose_spec]⟩
    simpa [e] using eval_sub_mem C (f := q) (I := I) (t := t) (by simp [e, hI]) fun u => (u.map f).ne_zero m
  suffices v - w ∈ N by simpa using this w
  rw [← Finset.univ_sum_single (v - w)]
  refine sum_mem fun a _ => ?_
  obtain ⟨b⟩ := (o a).nonempty_basis hp
  obtain ⟨b', hb⟩ := (s a).exists_basis hp l ((o a).2.map (s a) l) b
  have z : (s a).map ((v - w) a) = 0 := by simp [e]
  rw [← b.sum_repr ((v - w) a)] at z ⊢
  simp only [map_sum, map_smulₛₗ, ← hb] at z
  rw [← LinearMap.coe_single A, map_sum]
  exact sum_mem fun σ _ => by rw [map_smul]; exact H (Fintype.linearIndependent_iff.1 b'.linearIndependent _ z σ) _
end

variable {δ : ∀ a, Chars G C → (K a)ˣ →ₜ* Aˣ} {P Q : ∀ x, (∀ a, H (δ a x)) → A} {U Z : Set (Chars G C)} {χ : Chars G C}

variable (δ P U Z χ) in
def IsPolyAt : Prop := ∃ (g : Chars G C → C) (Q : _), Approx U g ∧ g χ ≠ 0 ∧
  IsPoly (monomials G C) U δ Q ∧ ∀ ψ ∈ U, g ψ ≠ 0 → ψ ∈ Z ∧ ∀ v, g ψ • P ψ v = Q ψ v

theorem IsPolyAt.comb (hU : Affinoid U) (h : IsPolyAt δ P U Z χ) (k : IsPolyAt δ Q U Z χ) (a b c : A) {R : ∀ x, (∀ a, H (δ a x)) → A}
    (e : ∀ x v, R x v = a * P x v + b * Q x v + c * (P x v * Q x v)) : IsPolyAt δ R U Z χ := by
  obtain ⟨g, P', g1, g2, g3, g4⟩ := h
  obtain ⟨f, Q', f1, f2, f3, f4⟩ := k
  refine ⟨_, _, g1.mul hU f1, mul_ne_zero g2 f2, .add (.add (.mul (.const (.const a)) (poly_smul f1.unif g3))
    (.mul (.const (.const b)) (poly_smul g1.unif f3))) (.mul (.const (.const c)) (g3.mul f3)), fun ψ m o => ?_⟩
  rw [mul_ne_zero_iff] at o
  exact ⟨(g4 ψ m o.1).1, fun v => by simp only [e, ← (g4 ψ m o.1).2, ← (f4 ψ m o.2).2, Algebra.smul_def, map_mul]; ring⟩

end ArtinSoluble.L.Blk.Red
