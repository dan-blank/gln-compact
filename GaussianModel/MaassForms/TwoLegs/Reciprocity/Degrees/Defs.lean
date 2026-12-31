import GaussianModel.MaassForms.Line.Values.Count
import GaussianModel.MaassForms.Descent.AlgebraicFamilies
import GaussianModel.MaassForms.RichFields.Stack
import GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section
namespace Maass.Legs.ReciprocityClassField.Degrees
open GaussianFoundations GaussianFoundations.Galois Filter Topology Set Line Descent MeasureTheory

variable {k k' : Lin} [Tensor k] [Complete k] [Tensor k'] [Complete k'] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P]

variable (k) in
structure Spectator extends Label k ℝ where
  uniform : toLabel.IsUniform
  own : Set Site
  W : Set Site
  countable : (W ∪ own).Countable
  on : toLabel.In (On own)
  apart : Disjoint W own

def Spectator.map (u : Spectator k) (j : SitedFieldEmbedding k k') : Spectator k' :=
  ⟨u.image j.toEmb, u.uniform.image _, u.own, u.W, u.countable, fun _ => j.on (u.on _), u.apart⟩

def IsSlope (r : ℝ → ℝ) (D ρ : ℝ) : Prop := ∀ D', r D + (D' - D) * ρ ≤ r D'

structure Steps (u : Spectator k) (B : Set P) (r : ℝ → ℝ) (U : P → ℝ → k.Sub Unit) : Prop where
  mono (x) : Monotone (U x)
  on (x D) : On u.W (U x D)
  zero : r 0 = 0
  slope : ∀ x ∈ B, ∀ D, IsSlope r D (rk (U x D))

variable {u : Spectator k} {T : Frame k G P} {M : Problem k G P} {m : Modulus G} {B : Set P} {r : ℝ → ℝ} {U : P → ℝ → k.Sub Unit} {N : ℝ → k.Sub Unit}
  {D D' ρ ρ' w : ℝ} {x : P}

theorem IsSlope.le (h : IsSlope r D ρ) (h' : IsSlope r D' ρ') (l : D < D') : ρ ≤ ρ' :=
  le_of_mul_le_mul_left (by linarith [h D', h' D]) (sub_pos.2 l)

theorem IsSlope.eq (h : IsSlope r D ρ) (d : HasDerivAt r ρ' D) : ρ' = ρ := sub_eq_zero.1 <|
  IsLocalMin.hasDerivAt_eq_zero (.of_forall fun t => by have := h t; simp only [Pi.sub_apply]; linarith) (d.sub (hasDerivAt_mul_const ρ))

theorem Spectator.off (u : Spectator k) {Y : k.Sub Unit} (o : On u.W Y) : On u.ownᶜ Y := On.compl o u.apart.symm

end Maass.Legs.ReciprocityClassField.Degrees
