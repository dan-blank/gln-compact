import GaussianModel.Foundations.Statement.LimitCategory
import GaussianModel.Foundations.Graphs.Boxes.Profile
import GaussianModel.Foundations.Defs.Code

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Filter Topology Statement
open scoped NNReal
variable {S D : Type} [SmallCategory S] [MonoidalCategory S] [SymmetricCategory S] [SmallCategory D] [Abelian D] [MonoidalCategory D]
  [Numbers D] (ι : S ⥤ D) [ι.Monoidal] {W : S} {Z : Flow} (A : Z → Subobject (ι.obj W))

section
variable {U V : S}

def IsStrict (Y : Subobject (ι.obj U)) : Prop := ∃ (G : S) (g : G ⟶ U), subobjectImage (ι.map g) ⊤ = Y

def IsStrictMap (f : ι.obj U ⟶ ι.obj V) : Prop := ∃ (G : S) (p : G ⟶ U) (q : G ⟶ V), Epi (ι.map p) ∧ ι.map p ≫ f = ι.map q

def tensorSubobject (Y : Subobject (ι.obj U)) (V : S) : Subobject (ι.obj (U ⊗ V)) := imageSubobject (Y.arrow ▷ ι.obj V ≫ μ ι U V)

def whisker (T : S) (f : ι.obj U ⟶ ι.obj V) : ι.obj (T ⊗ U) ⟶ ι.obj (T ⊗ V) := δ ι T U ≫ ι.obj T ◁ f ≫ μ ι T V

end

structure IsStep {E : D} (Y' Y : Subobject E) (a : ℝ) (X : Subobject E) : Prop where
  subbundles : IsSubbundle Y' ∧ IsSubbundle X ∧ IsSubbundle Y
  between : Y' ≤ X ∧ X ≤ Y
  above : ∀ᵐ s ∂Statement.slopes (modulo X Y'), a ≤ s
  below : ∀ᵐ s ∂Statement.slopes (modulo Y X), s < a

inductive Regular : ∀ {U : S}, Subobject (ι.obj U) → Prop
  | code (z) : Regular (A z)
  | strict {U} {Y : Subobject (ι.obj U)} : IsStrict ι Y → Regular Y
  | inf {U} {X Y : Subobject (ι.obj U)} : Regular X → Regular Y → Regular (X ⊓ Y)
  | cyl {U} {Y : Subobject (ι.obj U)} (V) : Regular Y → Regular (tensorSubobject ι Y V)
  | img {U V Y} {f : ι.obj U ⟶ ι.obj V} : IsStrictMap ι f → Regular Y → Regular (subobjectImage f Y)
  | preimg {U V Y} {f : ι.obj U ⟶ ι.obj V} : IsStrictMap ι f → Regular Y → Regular (preimg f Y)
  | limit {U} {Y : Subobject (ι.obj U)} (Q : ℕ → S) (X : ∀ n, Subobject (ι.obj (U ⊗ Q n))) : (∀ n, rank (ι.obj (Q n)) = 1) →
    (∀ n, Regular (X n)) → Tendsto (fun n => distance (X n) (tensorSubobject ι Y (Q n))) atTop (𝓝 0) → Regular Y
  | step {U a} {Y' Y X : Subobject (ι.obj U)} : Regular Y' → Regular Y → IsStep Y' Y a X → Regular X

inductive Expression : ∀ {U : S}, (Z → Subobject (ι.obj U)) → Prop
  | code (z) : Expression fun u => A (z * u)
  | strict {U} {Y : Subobject (ι.obj U)} : IsStrict ι Y → Expression fun _ => Y
  | inf {U} {X Y : Z → Subobject (ι.obj U)} : Expression X → Expression Y → Expression fun u => X u ⊓ Y u
  | cyl {U} {Y : Z → Subobject (ι.obj U)} (V) : Expression Y → Expression fun u => tensorSubobject ι (Y u) V
  | img {U V Y} {f : ι.obj U ⟶ ι.obj V} : IsStrictMap ι f → Expression Y → Expression fun u => subobjectImage f (Y u)
  | preimg {U V Y} {f : ι.obj U ⟶ ι.obj V} : IsStrictMap ι f → Expression Y → Expression fun u => preimg f (Y u)

structure Kernels (T : ℝ≥0 ⥤ S) where
  K (ψ : Z → ℝ) (w : ℝ≥0) (n : ℕ) : Subobject (ι.obj (T.obj w))
  cauchy {ψ} (w) : IsProfile ψ → Tendsto (fun n : ℕ × ℕ => distance (K ψ w n.1) (K ψ w n.2)) atTop (𝓝 0)
  algebraic {ψ} (w) : IsProfile ψ → ∀ ε > 0, ∃ Q X, rank (ι.obj Q) = 1 ∧ Expression ι A X ∧
    ∀ u, ∀ᶠ n in atTop, distance (X u) (tensorSubobject ι (K (fun z => ψ (z * u⁻¹)) w n) Q) < ε
  rank_K {ψ} (w) : IsProfile ψ → Tendsto (fun n => rank (K ψ w n : D)) atTop (𝓝 (max (w - ∫ z, ψ z) 0))
  sup {ψ φ} (w) : IsProfile ψ → IsProfile φ → Tendsto (fun n => distance (K (ψ ⊔ φ) w n) (K ψ w n ⊓ K φ w n)) atTop (𝓝 0)
  width {ψ w w'} (h : w ⟶ w') : IsProfile ψ → Tendsto (fun n => distance (K ψ w n) (preimg (ι.map (T.map h)) (K ψ w' n))) atTop (𝓝 0)

end GaussianFoundations.Cat
