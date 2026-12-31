import GaussianModel.QuaternionForms.Threefold.OrdinaryLines.Reduction
import GaussianModel.QuaternionForms.Threefold.OrdinaryLines.Gluing

noncomputable section
namespace QuaternionForms.Threefold
open Walls Variety Set Function Filter Topology MeasureTheory
open scoped Quaternion
set_option linter.unusedSectionVars false

section
variable {X X' : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] {H : Set (X → ENNReal)} [TopologicalSpace X']
  {H' : Set (X' → ENNReal)} {U : Set X} {φ f g : X → ℝ} {c : Multiset (Form X)}

variable (H c φ f g) in
structure IsSymbol : Prop where
  compact : HasCompactSupport φ
  smooth (x) : SmoothAt H φ x
  forms : ∀ q ∈ c, ∀ x ∈ tsupport φ, q.PosAt H x ∧ q.HessianAt H x
  affine : ∀ x ∈ tsupport φ, AffineAt H f x ∧ AffineAt H g x

omit [MeasurableSpace X] [BorelSpace X] [T2Space X] in
theorem IsSymbol.comap (s : IsSymbol H φ f g c) {π : X' → X} (p : Pulls π H' H) (k : IsProperMap π) :
    IsSymbol H' (φ ∘ π) (f ∘ π) (g ∘ π) (c.map (.comap π)) :=
  have l := tsupport_comp_subset_preimage φ p.1
  ⟨(k.isCompact_preimage s.1).of_isClosed_subset (isClosed_tsupport _) l, fun _ => p.smoothAt (s.2 _),
    Multiset.forall_mem_map_iff.2 fun q k _ m => (s.3 q k _ (l m)).imp (·.comap p) (·.comap p), fun _ m => (s.4 _ (l m)).imp p.affineAt p.affineAt⟩

variable [Boxed H] [SigmaCompactSpace X] (Y : Cut H U) (t : TestOn φ U) (F : SmoothOn H f (tsupport φ)) (G : SmoothOn H g (tsupport φ))
include t F G

end

variable {B R ι : Type} [NRing B] [Nontrivial B] [NRing R] [Fintype ι] (Z : Variety B R ι) {y : Pt B} [y.IsAnchored] {a : ℍ} {φ f g : Z.space y → ℝ}

end QuaternionForms.Threefold
