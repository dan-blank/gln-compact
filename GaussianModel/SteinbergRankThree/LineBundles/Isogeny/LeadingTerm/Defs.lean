import GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LeadingTerm.Multiaffine
import GaussianModel.SteinbergRankThree.LineBundles.Product.GradedModuleOfWeight
import GaussianModel.SteinbergRankThree.LineBundles.Product.Kunneth.LatticeGenerators

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Filter MeasureTheory Isogeny.Leading
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Δ H I B α : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H]
  [Group Δ] [MulAction Δ P] [MulAction Δ H] [Fintype I] [Fintype B] {j k : Cocycle σ P Δ} {ρ θ : σ → H → P → ℝ≥0}

variable [TatePeriod]

def Character.degree (u : Character P Δ) : Additive (Cocycle σ P Δ) × (I →₀ ℕ) := (.ofMul (u.cocycle 1), 0)

variable (B) in
abbrev toriPolar : Polarisation (B → Clˣ) (B → Period) := .pi fun _ => Torus.polarisation

@[simps] def Character.eval (b : B) : Character (B → Clˣ) (B → Period) := ⟨(· b), Pi.evalMonoidHom _ b, isFn_apply b, fun _ _ => rfl⟩

namespace Twist.Setup

variable {τ : Twist K} {L : Label K P Δ H} (Y : τ.Setup L I)

def count (j : Cocycle σ P Δ) (a : Additive (Cocycle σ P Δ) × (I →₀ ℕ)) : ℝ :=
  realModuleDim₂ (.span (Bop K)ᵐᵒᵖ (Y.twist ((L.sections (j * a.1.toMul * Y.cocycle τ.margin)).restrictScalars _) a.2 : Set L.Fun))

end Twist.Setup

class Twist.Leading (τ : Twist K) : Prop where
  eq {L : Label K (Fin 2 × Fin 2 → Clˣ) (Fin 2 × Fin 2 → Period) (Fin 2 × Fin 2 → Odometer)} (Y : τ.Setup L (Fin 2)) :
    (∀ a b, Y.y a b = .eval (a, b)) → let j := (toriPolar _).cocycle 1
    mixed [(Y.y 0 0).degree, (Y.y 0 1).degree, (Y.y 1 0).degree, (Y.y 1 1).degree] (Y.count j) = realModuleDim₂ (L.sections j) / 16 ∧
    determinant Y.y (fun u v => mixed [(0, .single 0 1), u.degree, v.degree, (0, .single 1 1)] (Y.count j)) = -realModuleDim₂ (L.sections j) / 4

end SteinbergRankThree.Bundles
