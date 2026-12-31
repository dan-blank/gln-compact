import GaussianModel.SteinbergRankThree.Coordinates.Laminations
import GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Newton
import GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Lagrange
import GaussianModel.SteinbergRankThree.PadicHalfSpace.Analytic.Cauchy

noncomputable section

namespace SteinbergRankThree.Coordinates.Theta
open Half
open scoped NNReal

variable [Datum] {𝕜 : Coef} {f f' : AffineLeaf → Cl} {q : Hs → Pol Cl} {P : Type} [Leaf P]

@[simps] def slide (a : Matrix (Fin 3) (Fin 3) ℚ_[ℓ]) (y : AffineLeaf) : AffineLeaf := (y.1, site y.1.vec a + y.2)

@[simp] theorem slide_zero (y) : slide 0 y = y := by simp [slide]

@[simp] theorem slide_slide (a b y) : slide a (slide b y) = slide (a + b) y := by simp [slide, add_assoc]

theorem ofShift_smul (a : D) (y : AffineLeaf) : Aff.ofShift a • y = slide (matL a) y := by simp [Aff.smul_affineLeaf, slide]

theorem ofShift_smul_affineTransversal (a : D) (x : AffineTransversal) : Aff.ofShift a • x = (x.1, addr a * x.1.1 + x.2) := by simp [Aff.smul_affineTransversal]

theorem ofLin_smul (γ : Γ) (y : AffineLeaf) : Aff.ofLin γ • y = (γ • y.1, (Hs.factor (unitMat γ.1) y.1)⁻¹ • y.2) := by simp [Aff.smul_affineLeaf]

@[fun_prop] theorem isFn_slide (a) : IsFn 𝕜 (slide a) := .prodMk isFn_fst <| isFn_pi fun j => (Hs.isFn_form isFn_fst (a j)).add ((isFn_apply j).comp isFn_snd)

@[irreducible] def fibrePol (f : AffineLeaf → Cl) (z : Hs) : Pol Cl := Classical.epsilon fun p => ∀ ζ, p.eval ζ = f (z, ζ)

def fibreCoeff (e : Fin 3 →₀ ℕ) (f : AffineLeaf → Cl) (z : Hs) : Cl := (fibrePol f z).coeff e

theorem fibrePol_eq {z} {p : Pol Cl} (h : ∀ ζ, p.eval ζ = f (z, ζ)) : fibrePol f z = p := by
  rw [fibrePol]; exact MvPolynomial.funext fun ζ => (Classical.epsilon_spec (p := fun p : Pol Cl => ∀ ζ, p.eval ζ = f (z, ζ)) ⟨p, h⟩ ζ).trans (h ζ).symm

@[simp] theorem fibrePol_eval (q : Hs → Pol Cl) : (fibrePol fun y => (q y.1).eval y.2) = q := funext fun _ => fibrePol_eq fun _ => rfl

theorem fibreCoeff_sum (F : Finset (Fin 3 →₀ ℕ)) (g : _ → Hs → Cl) (e) :
    (fibreCoeff e fun y => ∑ e ∈ F, g e y.1 * ∏ j, y.2 j ^ e j) = if e ∈ F then g e else 0 := by
  ext z
  rw [fibreCoeff, fibrePol_eq (p := ∑ e ∈ F, .monomial e (g e z)) (by simp [MvPolynomial.eval_monomial])]
  simp [MvPolynomial.coeff_sum, ite_apply]

theorem mem_region_aff {R} {y : AffineLeaf} : y ∈ region AffineLeaf R ↔ y.1 ∈ region Hs R ∧ ‖y.2‖₊ ≤ ℓ ^ R := by
  simp [pi_nnnorm_le_iff]

end SteinbergRankThree.Coordinates.Theta
