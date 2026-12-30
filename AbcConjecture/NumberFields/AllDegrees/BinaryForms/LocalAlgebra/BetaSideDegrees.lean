import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.FirstStageStatement

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.DegreeFree
open AbcNumberFields.BinaryForm (coLinear)
open AbcNumberFields.BinaryForm.AlgebraAtPrime (InverseTower WittDegree LowSumDegree lowSum twist)

namespace BetaSideDegrees

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

variable (p K r m) in
def CoeffLe (ω : Letter r → ℝ) (lam : ℝ) (x : WittVector p (O K (depOne r m))) : Prop :=
  ∀ j ≤ m, x.coeff j ∈ weightedDegreeLE p (depOne r m) K ω (lam * p ^ j / p ^ m)

theorem dLe_mono {ω : Letter r → ℝ} {γ γ' : ℝ} {Q : O K (depOne r m)} (h : Q ∈ weightedDegreeLE p (depOne r m) K ω γ)
    (hγ : γ ≤ γ') : Q ∈ weightedDegreeLE p (depOne r m) K ω γ' :=
  mem_dLe.2 fun a ha => (mem_dLe.1 h a ha).trans hγ

theorem CoeffLe.mono {ω : Letter r → ℝ} {lam lam' : ℝ} {x : WittVector p (O K (depOne r m))}
    (h : CoeffLe p K r m ω lam x) (hle : lam ≤ lam') : CoeffLe p K r m ω lam' x := fun j hj =>
  dLe_mono (h j hj) (by gcongr)

variable {ω : Letter r → ℝ}

theorem CoeffLe.mul (hW : WittDegree) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (O K (depOne r m))}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hx : CoeffLe p K r m ω lam x) (hy : CoeffLe p K r m ω mu y) :
    CoeffLe p K r m ω (lam + mu) (x * y) := fun j hj =>
  ((hW p K (depOne r m) m ω hω).1 x y lam mu hlam hmu hx hy j hj).1

theorem CoeffLe.add (hW : WittDegree) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (O K (depOne r m))}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hx : CoeffLe p K r m ω lam x) (hy : CoeffLe p K r m ω mu y) :
    CoeffLe p K r m ω (max lam mu) (x + y) := fun j hj =>
  ((hW p K (depOne r m) m ω hω).1 x y lam mu hlam hmu hx hy j hj).2.1

theorem CoeffLe.sub (hW : WittDegree) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (O K (depOne r m))}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hx : CoeffLe p K r m ω lam x) (hy : CoeffLe p K r m ω mu y) :
    CoeffLe p K r m ω (max lam mu) (x - y) := fun j hj =>
  ((hW p K (depOne r m) m ω hω).1 x y lam mu hlam hmu hx hy j hj).2.2

theorem CoeffLe.const (hW : WittDegree) (hω : ∀ l, 0 ≤ ω l) (c : WittVector p K) :
    CoeffLe p K r m ω 0 (WittVector.map C c) := fun j _ => by
  simpa using (hW p K (depOne r m) m ω hω).2.2.1 c j

theorem CoeffLe.pow (hW : WittDegree) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (hlam : 0 ≤ lam)
    {x : WittVector p (O K (depOne r m))} (hx : CoeffLe p K r m ω lam x) (n : ℕ) :
    CoeffLe p K r m ω (n * lam) (x ^ n) := by
  induction n with
  | zero =>
    have h1 := CoeffLe.const (r := r) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact ih.mul hW hω (by positivity) hlam hx

end Degrees

end BetaSideDegrees
end AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
