import Functoriality.SmallRank.Statements.SatoTate.GaloisData
import ForMathlib.Compatibility.ShortNames
import Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
import Functoriality.SmallRank.HarmonicAnalysis.TorusMeasures.MaximumPrinciple
import Functoriality.SmallRank.Algebra.LaurentPolynomials.DeepSets
import Functoriality.SmallRank.Algebra.LaurentPolynomials.LeadingTermUnits
import Functoriality.SmallRank.HarmonicAnalysis.TorusMeasures.SeparatingDirection
import Functoriality.SmallRank.RepresentationTheory.BasedRings.GaloisEmbeddings
section
open Filter Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace TopCoefficientRelation
variable {n : ℕ} {R B : Type} [CommRing R]

def L (b : Module.Basis B ℤ R) (v : W n → B) (M : W n) (f : IntLaurentPolynomialRing n) : R :=
  f.coeff.sum fun w c => c • b (v (M + w))

variable (b : Module.Basis B ℤ R) (v : W n → B)

theorem L_zero (M : W n) : L b v M 0 = 0 := by simp [L]

theorem L_add (M : W n) (f g : IntLaurentPolynomialRing n) : L b v M (f + g) = L b v M f + L b v M g := by
  unfold L
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (by simp) (by intros; simp [add_smul])

theorem shiftedBasisMap_smul_monomial (M w : W n) (c : ℤ) : L b v M (c • laurentMonomial₃ w) = c • b (v (M + w)) := by
  unfold L
  rw [AddMonoidAlgebra.coeff_smul]
  simp [laurentMonomial₃, Finsupp.sum_single_index]

theorem weightFunctional_laurentMonomial (M w : W n) : L b v M (laurentMonomial₃ w) = b (v (M + w)) := by
  simpa using shiftedBasisMap_smul_monomial b v M w 1

theorem weightFunctional_laurentMonomial_mul (M a : W n) (f : IntLaurentPolynomialRing n) : L b v M (laurentMonomial₃ a * f) = L b v (M + a) f := by
  induction f using IntLaurentPolynomialRing.ind with
  | h0 => simp [L_zero]
  | hadd f g hf hg => simp only [mul_add, L_add, hf, hg]
  | hm w c =>
    rw [mul_smul_comm, ← laurentMonomial_add, shiftedBasisMap_smul_monomial, shiftedBasisMap_smul_monomial, add_assoc]

theorem L_smul (M : W n) (c : ℤ) (f : IntLaurentPolynomialRing n) : L b v M (c • f) = c • L b v M f := by
  induction f using IntLaurentPolynomialRing.ind with
  | h0 => simp [L_zero]
  | hadd f g hf hg => simp only [smul_add, L_add, hf, hg]
  | hm w d => rw [smul_smul, shiftedBasisMap_smul_monomial, shiftedBasisMap_smul_monomial, smul_smul]

theorem repr_L (M : W n) (f : IntLaurentPolynomialRing n) (e : B) :
    b.repr (L b v M f) e = f.coeff.sum fun w c => if v (M + w) = e then c else 0 := by
  unfold L Finsupp.sum
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_zsmul, b.repr_self]
  simp [Finsupp.single_apply]

variable {b v}

structure Good (v : W n → B) (Dp : Set (W n)) : Prop where
  mem : ∀ᶠ M in deep n, M ∈ Dp
  inj : Set.InjOn v Dp

theorem Good.near {Dp : Set (W n)} (h : Good v Dp) (T : Finset (W n)) :
    ∀ᶠ M in deep n, ∀ u ∈ T, M + u ∈ Dp :=
  (Filter.eventually_all_finset T).2 fun u _ => deep_shift_ev u h.mem

theorem repr_L_of {Dp : Set (W n)} (h : Good v Dp) {M : W n} {f : IntLaurentPolynomialRing n} {w : W n}
    (hM : ∀ u ∈ insert w f.coeff.support, M + u ∈ Dp) : b.repr (L b v M f) (v (M + w)) = f.coeff w := by
  rw [repr_L, Finsupp.sum]
  have key : ∀ u ∈ f.coeff.support, (if v (M + u) = v (M + w) then f.coeff u else 0) =
      if u = w then f.coeff u else 0 := by
    intro u hu
    have : v (M + u) = v (M + w) ↔ u = w := ⟨fun e => add_left_cancel (h.inj
      (hM u (Finset.mem_insert_of_mem hu)) (hM w (Finset.mem_insert_self _ _)) e), fun e => by rw [e]⟩
    simp only [this]
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
  split_ifs with hw
  · rfl
  · exact (by simpa using hw : f.coeff w = 0).symm

theorem repr_L_ev {Dp : Set (W n)} (h : Good v Dp) (f : IntLaurentPolynomialRing n) (w : W n) :
    ∀ᶠ M in deep n, b.repr (L b v M f) (v (M + w)) = f.coeff w :=
  (h.near (insert w f.coeff.support)).mono fun _ hM => repr_L_of h hM

def Rep (b : Module.Basis B ℤ R) (v : W n → B) (x : R) (f : IntLaurentPolynomialRing n) : Prop :=
  ∀ᶠ M in deep n, x * b (v M) = L b v M f

theorem Rep.mulL {x : R} {f : IntLaurentPolynomialRing n} (h : Rep b v x f) (g : IntLaurentPolynomialRing n) :
    ∀ᶠ M in deep n, x * L b v M g = L b v M (f * g) := by
  induction g using IntLaurentPolynomialRing.ind with
  | h0 => simp [L_zero]
  | hadd g g' h1 h2 =>
    filter_upwards [h1, h2] with M a1 a2
    rw [L_add, mul_add, a1, a2, mul_add, L_add]
  | hm w c =>
    filter_upwards [deep_shift_ev w h] with M hM
    rw [shiftedBasisMap_smul_monomial, mul_smul_comm, hM, mul_smul_comm, mul_comm f, L_smul, weightFunctional_laurentMonomial_mul]

theorem Rep.add {x y : R} {f g : IntLaurentPolynomialRing n} (h : Rep b v x f) (h' : Rep b v y g) : Rep b v (x + y) (f + g) := by
  filter_upwards [h, h'] with M a1 a2
  rw [add_mul, a1, a2, L_add]

theorem Rep.mul {x y : R} {f g : IntLaurentPolynomialRing n} (h : Rep b v x f) (h' : Rep b v y g) : Rep b v (x * y) (f * g) := by
  filter_upwards [h', h.mulL g] with M a1 a2
  rw [mul_assoc, a1, a2]

theorem rep_one : Rep b v (1 : R) (1 : IntLaurentPolynomialRing n) := Eventually.of_forall fun M => by
  rw [one_mul, ← laurentMonomial_zero₄, weightFunctional_laurentMonomial, add_zero]

theorem Rep.eq {Dp : Set (W n)} (hg : Good v Dp) {x : R} {f g : IntLaurentPolynomialRing n} (h : Rep b v x f) (h' : Rep b v x g) :
    f = g := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun w => ?_)
  obtain ⟨M, h1, h2, h3, h4⟩ := (h.and (h'.and ((repr_L_ev (b := b) hg f w).and (repr_L_ev (b := b) hg g w)))).exists
  rw [← h3, ← h4, ← h1, ← h2]

end TopCoefficientRelation
end SchurFunctorLifts
end
end
section
open Filter Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace TopCoefficientRelation
variable {n : ℕ} {R B : Type} [CommRing R] {b : Module.Basis B ℤ R} {v : W n → B}

def Sup (S : Finset (W n)) (g : IntLaurentPolynomialRing n) : Prop := ∀ w, w ∉ S → g.coeff w = 0

theorem Sup.sub {S : Finset (W n)} {f g : IntLaurentPolynomialRing n} (hf : Sup S f) (hg : Sup S g) : Sup S (f - g) := by
  intro w hw
  have h1 := hf w hw
  have h2 := hg w hw
  rw [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, h1, h2]
  simp

end TopCoefficientRelation
end SchurFunctorLifts
end
end
section
open Filter Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace TopCoefficientRelation
variable {n : ℕ} {R B : Type} [CommRing R] {b : Module.Basis B ℤ R} {v : W n → B}

def Pos (b : Module.Basis B ℤ R) (y : R) : Prop := ∀ e, 0 ≤ b.repr y e

theorem expand (b : Module.Basis B ℤ R) (y : R) : y = ∑ a ∈ (b.repr y).support, b.repr y a • b a := by
  conv_lhs => rw [← b.linearCombination_repr y]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]

theorem Pos.sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℤ) (y : ι → R) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hy : ∀ i ∈ s, Pos b (y i)) : Pos b (∑ i ∈ s, c i • y i) := by
  intro e
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_nonneg fun i hi => ?_
  rw [map_zsmul, Finsupp.smul_apply]
  simpa using mul_nonneg (hc i hi) (hy i hi e)

theorem pos_b (a : B) : Pos b (b a) := fun e => by
  rw [b.repr_self, Finsupp.single_apply]; split_ifs <;> simp

theorem Pos.mul (hb : ∀ a c e, 0 ≤ b.repr (b a * b c) e) {y z : R} (hy : Pos b y) (hz : Pos b z) :
    Pos b (y * z) := by
  have h1 : ∀ c, Pos b (y * b c) := fun c => by
    have : y * b c = ∑ a ∈ (b.repr y).support, b.repr y a • (b a * b c) := by
      conv_lhs => rw [expand b y]
      rw [Finset.sum_mul]; simp only [smul_mul_assoc]
    rw [this]
    exact Pos.sum_smul _ _ _ (fun a _ => hy a) fun a _ e => hb a c e
  have : y * z = ∑ c ∈ (b.repr z).support, b.repr z c • (y * b c) := by
    conv_lhs => rw [expand b z]
    rw [Finset.mul_sum]; simp only [mul_smul_comm]
  rw [this]
  exact Pos.sum_smul _ _ _ (fun a _ => hz a) fun c _ => h1 c

theorem Pos.pow (hb : ∀ a c e, 0 ≤ b.repr (b a * b c) e) {o : B} (ho : b o = 1) {y : R} (hy : Pos b y)
    (i : ℕ) : Pos b (y ^ i) := by
  induction i with
  | zero => rw [pow_zero, ← ho]; exact pos_b o
  | succ i ih => rw [pow_succ]; exact ih.mul hb hy

theorem Sup.support {S : Finset (W n)} {g : IntLaurentPolynomialRing n} (h : Sup S g) : g.coeff.support ⊆ S := fun u hu => by
  by_contra hc
  exact (Finsupp.mem_support_iff.1 hu) (h u hc)

theorem Rep.pow {x : R} {f : IntLaurentPolynomialRing n} (h : Rep b v x f) (i : ℕ) : Rep b v (x ^ i) (f ^ i) := by
  induction i with
  | zero => simpa using rep_one
  | succ i ih => rw [pow_succ, pow_succ]; exact ih.mul h

end TopCoefficientRelation
end SchurFunctorLifts
end
end
section
open Filter Cardinal
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace LeadingTermTranscendence
variable {n : ℕ}

def L (M : W n) (d : Fin n →₀ ℕ) : W n := ∑ r, d r • (M + er r)

end LeadingTermTranscendence

end SchurFunctorLifts
end
end
