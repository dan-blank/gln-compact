import GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LeadingTerm.Defs
import GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.TwistedModule
import GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.UntwistedLattices
import GaussianModel.SteinbergRankThree.LineBundles.Product.Multiplicativity
import GaussianModel.SteinbergRankThree.LineBundles.Product.Kunneth.ComplementaryParts

noncomputable section
namespace SteinbergRankThree.Bundles.Leading
open GaussianFoundations Maass RankTwoForms Half Lam Filter MeasureTheory Twist
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Δ H I A B κ : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H]
  [Group Δ] [MulAction Δ P] [MulAction Δ H] [Fintype I] [Fintype A] [Fintype B]

@[simps] def evalMap (a : A) : Map (A → P) (A → Δ) (A → H) P Δ H :=
  ⟨Pi.evalMonoidHom _ a, (· a), (· a), isFn_apply a, continuous_apply a, measurable_pi_apply a, fun _ _ => rfl, fun _ _ => rfl⟩

instance (L : Jets K P) : Nonsingular K L.Fun := .of_forms L.jetAt fun _ h => Jets.Fun.ext h

variable [TatePeriod]

@[simps] def tuple (x : A → Map P Δ H Hs Γ G) (y : B → Map P Δ H Clˣ Period Odometer) : Map P Δ H (Pt A B) (ProductGroup A B) (Tr A B) where
  hom := .mk' (fun γ => .mk (x · |>.hom γ) (y · |>.hom γ)) fun _ _ => ProductGroup.ext (by simp) (by simp)
  leaf z := .mk (x · |>.leaf z) (y · |>.leaf z)
  base g := .mk (x · |>.base g) (y · |>.base g)
  isFn := Pt.isFn_mk (x · |>.isFn) (y · |>.isFn)
  continuous := continuous_pi fun | .inl a => (x a).continuous | .inr b => (y b).continuous
  measurable := measurable_pi_iff.2 fun | .inl a => (x a).measurable | .inr b => (y b).measurable
  leaf_smul _ _ := Pt.ext (x · |>.leaf_smul ..) (y · |>.leaf_smul ..)
  base_smul _ _ := Tr.ext (x · |>.base_smul ..) (y · |>.base_smul ..)

variable (A B) in
def nefSubmonoid : AddSubmonoid (Line.tame (Tr A B) (polar A B)) := ⟨⟨{μ | μ.1.Nef}, Line.Nef.add⟩, Line.Nef.zero⟩

@[simps!] def pullWt (a : A → I) (b : B → I × Fin 2) : Line.tame (Tr A B) (polar A B) →+ (weights I).Λ :=
  .mk' (fun μ => (⟨_, (Map.pull a b).tame (Map.tame_pull a b) μ.2⟩, 0)) fun _ _ => Prod.ext rfl (by simp)

variable [DecidableEq A] [DecidableEq I] {τ : Twist K} {Z : τ.Stage I} (R : Z.Row A) {D : ThickGraphForest σ A κ} {w : A → ℝ} {r : Sheaf σ A}

variable [τ.Sound]

def degree : nefSubmonoid Empty (I × Fin 2) × (I →₀ ℕ) →+ Additive (Cocycle σ (I × Fin 2 → Clˣ) (I × Fin 2 → Period)) × (I →₀ ℕ) :=
  .prodMap (.mk' (fun ν => .ofMul (((tuple (H := _ → Odometer) Empty.elim evalMap).line ν.1.1).cocycle 1)) fun _ _ =>
    (congrArg (Line.cocycle · 1) (map_add ..)).trans (Line.add_cocycle ..)) (.id _)

end SteinbergRankThree.Bundles.Leading
