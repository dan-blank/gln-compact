import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.FormalCocycles
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.GenericForms.FinitelyManyClasses
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.InnerElements

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {n : ℕ}
def pointCocycleClass (A : Cu X Q) (l : Fin n → Q → ℂ_[p]) (V : A.P) (s : X.Au) (i : Fin n) : ℂ_[p] := l i (A.π (Classical.epsilon fun g => g ∈ A.J ∧ s • V.1 = g • V.1))
theorem pointCocycleClass_eq {A : Cu X Q} (l : Fin n → Q → ℂ_[p]) {V : A.P} {s g : X.Au} (m : g ∈ A.J) (e : s • V.1 = g • V.1) : pointCocycleClass A l V s = fun i => l i (A.π g) :=
  have := Classical.epsilon_spec (p := fun g => g ∈ A.J ∧ s • V.1 = g • V.1) ⟨g, m, e⟩
  funext fun i => congrArg (l i) (k2_pi A this.1 m (this.2.symm.trans e))
theorem padicAbsGaloisGroup_smul_add (σ : padicAbsGaloisGroup p) (a b : ℂ_[p]) : σ • (a + b) = σ • a + σ • b := map_add (galoisExtendCompletion σ) a b
theorem padicAbsGaloisGroup_smul_sub (σ : padicAbsGaloisGroup p) (a b : ℂ_[p]) : σ • (a - b) = σ • a - σ • b := map_sub (galoisExtendCompletion σ) a b
variable (X) in
def twistedCoboundaryHom : (Fin n → ℂ_[p]) →+ X.Au → Fin n → ℂ_[p] := .mk' (fun c s i => zC p (X.χ s) * X.res s • c i - c i) fun a b => by
  funext s i
  simp only [Pi.add_apply, padicAbsGaloisGroup_smul_add]
  ring
variable (Δ : Subgroup X.Au) (T : Finset (Fin n → ℂ_[p]))
def closedSpanAddSubgroup : AddSubgroup (Fin n → ℂ_[p]) := (AddSubgroup.closure (T : Set (Fin n → ℂ_[p]))).topologicalClosure
variable {Δ T}
theorem closedSpanAddSubgroup_iff {c} : c ∈ closedSpanAddSubgroup T ↔ ∃ a : T → ℤ_[p], ∑ t, zC p (a t) • t.1 = c := by
  refine ⟨exists_padicInt_combination_of_mem_closure T, ?_⟩
  rintro ⟨a, rfl⟩
  refine sum_mem fun t _ => PadicInt.denseRange_intCast.induction_on (a t) ((AddSubgroup.isClosed_topologicalClosure _).preimage
    ((AddMonoidHomClass.isometry_of_norm _ norm_zC₂).continuous.smul continuous_const)) fun k => ?_
  rw [map_intCast, Int.cast_smul_eq_zsmul]
  exact zsmul_mem (AddSubgroup.le_topologicalClosure _ (AddSubgroup.subset_closure t.2)) k
theorem mem_span_of_mem_closedSpanAddSubgroup {c} (h : c ∈ closedSpanAddSubgroup T) : c ∈ Submodule.span ℚ_[p] (T : Set (Fin n → ℂ_[p])) := by
  obtain ⟨a, rfl⟩ := closedSpanAddSubgroup_iff.1 h
  exact sum_mem fun t _ => (funext fun j => Algebra.smul_def (a t : ℚ_[p]) (t.1 j) : (a t : ℚ_[p]) • t.1 = zC p (a t) • t.1) ▸ Submodule.smul_mem _ _ (Submodule.subset_span t.2)
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (hp : p ≠ 2) {A : Cu X Q} (tg : A.IsProPGroupOfCurve₂)
include hp tg
theorem exists_values_mem_closedSpanAddSubgroup {l : Fin n → Q → ℂ_[p]} (z : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (l i)) : ∃ T, ∀ q, (l · q) ∈ closedSpanAddSubgroup T := by
  classical
  obtain ⟨r, x, -, -, gx⟩ := (j_R.2.2.2.2 p X hp Q A ⟨⊤, Subgroup.normal_top⟩ tg).1
  refine ⟨Finset.univ.image fun j i => l i (x j), fun q => ?_⟩
  obtain ⟨d, hd⟩ := gx q trivial
  rw [show (l · q) = ∑ j, zC p (d j) • fun i => l i (x j) from funext fun i => by simp [hd _ (z i)]]
  exact sum_mem fun j _ => closedSpanAddSubgroup_iff.2 ⟨Pi.single ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ (d j), by simp [Pi.single_apply, apply_ite]⟩
end ProPGrothendieck.HyperbolicCurves
