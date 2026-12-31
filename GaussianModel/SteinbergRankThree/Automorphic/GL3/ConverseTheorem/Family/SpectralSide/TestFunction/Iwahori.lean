import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.Defs
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup

noncomputable section
namespace AutomorphicGLn.Family.Spectral
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField MeasureTheory ComplexConjugate

variable {k : Type} [Field k] [NumberField k] {n p₀ p₁ : ℕ} {ψ : AddChar (Adele k) Circle}
  {q q' : ℕ} {a b g u κ : G k n}

theorem isInt_sub_one (h : g ∈ PrincipalCongruenceAdelic k n 1) (i j) : IsInt ((g.1 - 1) i j) := (h.2.2 i j).isInt

theorem mul_sub_one_apply (a b : G k n) (i j) :
    ((a * b).1 - 1) i j = (a.1 - 1) i j + (b.1 - 1) i j + ∑ l, (a.1 - 1) i l * (b.1 - 1) l j := by
  rw [← Matrix.mul_apply, ← Matrix.add_apply, ← Matrix.add_apply]
  refine Matrix.ext_iff.2 ?_ i j
  rw [Units.val_mul]
  noncomm_ring

variable (k n) in
def Iwahori (p₀ q : ℕ) : Subgroup (G k n) where
  carrier := iwahori k n p₀ q
  one_mem' := ⟨Subgroup.one_mem _, by simp, by simp⟩
  mul_mem' {a b} ha hb := by
    refine ⟨Subgroup.mul_mem _ ha.1 hb.1, fun i j h => ?_, fun i j h => ?_⟩ <;> rw [mul_sub_one_apply]
    · refine ((ha.2.1 i j h).add (hb.2.1 i j h)).add (.sum fun l _ => ?_)
      rcases le_total l i with hl | hl
      · exact (ha.2.1 i l hl).mul_right (isInt_sub_one hb.1 _ _)
      · exact (hb.2.1 l j (h.trans hl)).mul_left (isInt_sub_one ha.1 _ _)
    · exact ((ha.2.2 i j h).add (hb.2.2 i j h)).add (.sum fun l _ => (ha.2.2 i l h).mul_right (isInt_sub_one hb.1 _ _))
  inv_mem' {a} ha := by
    have hb := Subgroup.inv_mem _ ha.1
    have e (i j) : (a⁻¹.1 - 1) i j = -((a.1 - 1) i j + ∑ l, (a.1 - 1) i l * (a⁻¹.1 - 1) l j) := by
      have := mul_sub_one_apply a a⁻¹ i j
      rw [mul_inv_cancel, Units.val_one, sub_self, Matrix.zero_apply] at this
      linear_combination -this
    refine ⟨hb, fun i => ?_, fun i j h => ?_⟩
    · induction i using WellFoundedGT.induction with | _ i ih => ?_
      intro j h
      rw [e]
      refine ((ha.2.1 i j h).add (.sum fun l _ => ?_)).neg
      rcases le_or_gt l i with hl | hl
      · exact (ha.2.1 i l hl).mul_right (isInt_sub_one hb _ _)
      · exact (ih l hl j (h.trans hl.le)).mul_left (isInt_sub_one ha.1 _ _)
    · rw [e]
      exact ((ha.2.2 i j h).add (.sum fun l _ => (ha.2.2 i l h).mul_right (isInt_sub_one hb _ _))).neg

theorem principalCongruenceAdelic_le_Iwahori (h : p₀ ∣ q') (h' : q ∣ q') : PrincipalCongruenceAdelic k n q' ≤ Iwahori k n p₀ q := fun _ hg =>
  ⟨principalCongruenceAdelic_mono (one_dvd _) hg, fun i j _ => (hg.2.2 i j).of_dvd h, fun i j _ => (hg.2.2 i j).of_dvd h'⟩

theorem fst_sub_one_apply (h : infPart g = 1) (i j) : ((g.1 - 1) i j).1 = 0 :=
  sub_eq_zero.2 ((agree_none_iff (a := g) (b := 1)).2 (by simpa using h) i j)

def affineForm (p₀ : ℕ) (A : Matrix (Fin n) (Fin n) (Adele k)) : Adele k :=
  ∑ i : Fin n, ∑ j : Fin n with i.1 + 1 = j.1, A i j +
    principal k (p₀ : k)⁻¹ * ∑ i : Fin n with i.1 + 1 = n, ∑ j : Fin n with j.1 = 0, A i j

theorem affineForm_add (A B : Matrix (Fin n) (Fin n) (Adele k)) :
    affineForm p₀ (A + B) = affineForm p₀ A + affineForm p₀ B := by
  simp only [affineForm, Matrix.add_apply, Finset.sum_add_distrib]
  ring

theorem affine_eq_affineForm (hn : 3 ≤ n) (g : G k n) : affine ψ p₀ g = ψ (affineForm p₀ (g.1 - 1)) := by
  have : affineForm p₀ (1 : Matrix (Fin n) (Fin n) (Adele k)) = 0 := by
    rw [affineForm, Finset.sum_eq_zero, Finset.sum_eq_zero, mul_zero, add_zero] <;>
    · refine fun i hi => Finset.sum_eq_zero fun j hj => Matrix.one_apply_ne ?_
      simp only [Finset.mem_filter] at hi hj
      omega
  rw [← add_zero (affineForm _ _), ← this, ← affineForm_add, sub_add_cancel, affineForm, AddChar.map_add_eq_mul]
  rfl

theorem char_affineForm (hψ : IsChar p₀ ψ) {A : Matrix (Fin n) (Fin n) (Adele k)} (h0 : ∀ i j, (A i j).1 = 0)
    (h1 : ∀ i j : Fin n, i.1 + 1 = j.1 → IsMul p₀ (A i j))
    (h2 : ∀ i j : Fin n, i.1 + 1 = n → j.1 = 0 → IsMul (p₀ * p₀) (A i j)) : ψ (affineForm p₀ A) = 1 := by
  have hp := hψ.prime.ne_zero
  refine hψ.eq_one (.add (.sum fun i _ => .sum fun j hj => h1 i j (by simpa using hj)) ?_) (by simp [affineForm, Prod.fst_sum, h0])
  have : IsMul (p₀ * p₀) (∑ i : Fin n with i.1 + 1 = n, ∑ j : Fin n with j.1 = 0, A i j) :=
    .sum fun i hi => .sum fun j hj => h2 i j (by simpa using hi) (by simpa using hj)
  obtain ⟨y, hy, e⟩ := (isMul_iff_exists (mul_ne_zero hp hp)).1 this
  have inv : principal k (p₀ : k)⁻¹ * p₀ = 1 := by
    rw [← map_natCast (principal k), ← map_mul, inv_mul_cancel₀ (by exact_mod_cast hp), map_one]
  rw [e, Nat.cast_mul, ← mul_assoc, ← mul_assoc, inv, one_mul]
  exact (isMul_self p₀).mul_right hy

theorem affine_of_mem_principalCongruenceAdelic (hψ : IsChar p₀ ψ) (hn : 3 ≤ n) (ha : a ∈ PrincipalCongruenceAdelic k n (p₀ ^ 2)) : affine ψ p₀ a = 1 := by
  rw [affine_eq_affineForm hn, char_affineForm hψ (fst_sub_one_apply ha.1)
    (fun i j _ => (ha.2.2 i j).of_dvd (dvd_pow_self _ two_ne_zero)) fun i j _ _ => sq p₀ ▸ ha.2.2 i j, Circle.coe_one]

end AutomorphicGLn.Family.Spectral
