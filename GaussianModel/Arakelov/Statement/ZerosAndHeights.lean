import GaussianModel.Arakelov.Statement.ClassicalCycles
import GaussianModel.Varieties.Statement
import GaussianModel.RationalPoints.Statement.Points

noncomputable section
namespace Arakelov.Statement
open Filter MvPolynomial TensorProduct GaussianVarieties GaussianVarieties.Statement Setting
open GaussianFoundations.Points (Point line)
open scoped InnerProductSpace
variable [Setting]

def IsRational [Module Qbar L.M] (P : Point Qbar L) : Prop :=
  P.Over Kbar.toClass ∧ ∃ (n : ℕ) (ρ : G →ₜ* Matrix (Fin n) (Fin n) ℂ), ∀ g, ρ g = 1 → galExt g (P line) = P line

structure First where
  [ground : GaussianFoundations.Points.Ground Qbar]
  [module : Module Qbar L.M]
  [scalars : GaussianFoundations.Points.Scalars Qbar L]
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  cls : Point Qbar L → H
  dense : Dense (Submodule.span ℂ (cls '' {P | IsRational P}) : Set H)
  sum {P Q S} : IsRational P → IsRational Q → P.IsSum Q S →
    cls S = cls P + cls Q ∧ S.canonical = P.canonical + Q.canonical + 2 * (⟪cls P, cls Q⟫_ℂ).re
  turn {P Q} : IsRational P → P.IsTurn Q → cls Q = Complex.I • cls P
  copy {P} {Q : Point Qbar L} (g) : IsRational P → Q line = GaussianFoundations.perm g (P line) → cls Q = cls P
  act : Z →* H →L[ℂ] H
  translate {P} {Q : Point Qbar L} (z) : IsRational P → Q line = Setting.act z (P line) → cls Q = act z (cls P)

attribute [instance] First.normed First.inner First.complete

section
variable {γ : Germs F R} {σ : Z → Qbar ≃+* Qbar} (T : EquivariantWeilCohomology γ modulus σ fun z => actOp z) (B : First) {X : Factor}

namespace First

def both (z : Z) : Module.End ℂ (T.H X ⊗[ℂ] B.H) := map (T.act z).toLinearMap (B.act z).toLinearMap

variable (X) in
def deningerCohomology (j : ℕ) : Submodule ℂ (T.H X ⊗[ℂ] B.H) :=
  ((T.deg X j).subtype.rTensor B.H).range ⊓ ⨅ (z) (_ : modulus z = 1), (B.both T z).eigenspace 1

variable (X) in
def eigen (j : ℕ) (s : ℂ) := B.deningerCohomology T X j ⊓ ⨅ z, (B.both T z).eigenspace (modulus z ^ s)

def Cup (x y : T.H X ⊗[ℂ] B.H) (c : ℂ) : Prop := ∀ (n : ℕ) (α β : Fin n → T.H X) (u v : Fin n → B.H),
  x = ∑ a, α a ⊗ₜ u a → y = ∑ b, β b ⊗ₜ v b → c = ∑ a, ∑ b, T.integral (T.conj (α a) * β b) * ⟪u a, v b⟫_ℂ

end First
end

namespace First
variable {γ : Germs F R} {σ : Z → Qbar ≃+* Qbar} (T : EquivariantWeilCohomology γ modulus σ fun z => actOp z) (B : First)

structure Spectrum : Prop where
  zeros (X j) (θ : ℕ → Z) : (∀ᶠ p in atTop, p.Prime → modulus (θ p) = p ∧ T.Counts X p (θ p)) → ∀ᶠ N in atTop,
    ∃ f, Continues (fun p => (T.on X j (θ p)).charpoly.roots) N j f ∧
      ∀ s : ℂ, Module.rank ℂ (B.eigen T X j s) = (if (j : ℝ) / 2 < s.re then analyticOrderNatAt f s else 0 : ℕ)
  discrete (X j) : ∀ x ∈ B.deningerCohomology T X j, (∀ j' s, ∀ y ∈ B.eigen T X j' s, B.Cup T x y 0) → x = 0

end First
end Arakelov.Statement
