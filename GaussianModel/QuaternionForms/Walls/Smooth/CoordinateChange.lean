import GaussianModel.QuaternionForms.Walls.Smooth.Functions

noncomputable section
namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff

variable {X X' X'' κ : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X''] {H H₁ : Set (X → ℝ≥0∞)} {H' : Set (X' → ℝ≥0∞)}
  {H'' : Set (X'' → ℝ≥0∞)} {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : X} {K U V : Set X} {f g φ ψ : X → ℝ} {u w : X → F} {h : X → ℝ≥0∞} {r : ℝ} {q : Form X} {c c' : Multiset (Form X)} {π : X' → X}

open Elem

theorem Pulls.of_subset (s : H₁ ⊆ H) : Pulls id H H₁ := ⟨continuous_id, (s ·)⟩

theorem Pulls.comp {τ : X'' → X'} (p : Pulls π H' H) (k : Pulls τ H'' H') : Pulls (π ∘ τ) H'' H :=
  ⟨p.continuous.comp k.continuous, fun m => k.mem (p.mem m)⟩

theorem Pulls.tendsto (p : Pulls π H' H) (y) : Tendsto π (boxes H' y) (boxes H (π y)) :=
  tendsto_iInf.2 fun _ => tendsto_iInf.2 fun m => tendsto_iInf.2 fun k => tendsto_comap_iff.2 (tendsto_coord (p.mem m) (k.comp p.continuous))

theorem Pulls.isRegion (p : Pulls π H' H) (o : IsRegion H U) : IsRegion H' (π ⁻¹' U) := fun y m => p.tendsto y (o _ m)

theorem Pulls.linearOn (p : Pulls π H' H) (a : f ∈ linearOn H K) : f ∘ π ∈ linearOn H' (π ⁻¹' K) :=
  linearOn_induction (P := fun f => f ∘ π ∈ Walls.linearOn H' (π ⁻¹' K)) a one_mem_linearOn
    (fun _ m k n => coord_mem_linearOn (p.mem m) (k.comp p.continuous.continuousOn fun _ => id) fun _ => n _) (fun _ _ => add_mem)
    fun r _ => Submodule.smul_mem _ r

theorem Pulls.polyhedralOn (p : Pulls π H' H) (a : PolyhedralOn H f K) : PolyhedralOn H' (f ∘ π) (π ⁻¹' K) :=
  let ⟨n, _, m, e⟩ := a
  ⟨n, _, fun a => p.linearOn (m a), fun _ => e _⟩

theorem Pulls.affineOn (p : Pulls π H' H) (a : AffineOn H f K) : AffineOn H' (f ∘ π) (π ⁻¹' K) := fun ε q =>
  let ⟨_, m, b⟩ := a ε q
  ⟨_, p.linearOn m, fun _ => b _⟩

theorem Pulls.concOn (p : Pulls π H' H) (a : PolyhedralLimitOn H f K) : PolyhedralLimitOn H' (f ∘ π) (π ⁻¹' K) := fun ε q =>
  let ⟨_, m, b⟩ := a ε q
  ⟨_, p.polyhedralOn m, fun _ => b _⟩

theorem Pulls.affineAt {y} (p : Pulls π H' H) (a : AffineAt H f (π y)) : AffineAt H' (f ∘ π) y :=
  let ⟨_, m, a⟩ := a
  ⟨_, p.tendsto y m, p.affineOn a⟩

theorem Pulls.smoothAt {y} (p : Pulls π H' H) (a : SmoothAt H u (π y)) : SmoothAt H' (u ∘ π) y :=
  let ⟨n, _, Φ, d, a, e⟩ := a
  ⟨n, _, Φ, d, fun i => p.affineAt (a i), p.tendsto y e⟩

theorem Form.SmoothAt.comap {y} (a : q.SmoothAt H (π y)) (p : Pulls π H' H) : (q.comap π).SmoothAt H' y := by
  cases q
  exacts [p.smoothAt a, a.imp p.smoothAt p.smoothAt]

theorem Form.PosAt.comap {y} (a : q.PosAt H (π y)) (p : Pulls π H' H) : (q.comap π).PosAt H' y := by
  cases q
  · obtain ⟨n, _, Φ, d, a, e⟩ := a
    exact ⟨n, _, Φ, d, fun i => p.affineAt (a i), p.tendsto y e⟩
  · exact ⟨a.1 ▸ rfl, p.smoothAt a.2⟩

theorem Form.HessianAt.comap {y} (a : q.HessianAt H (π y)) (p : Pulls π H' H) : (q.comap π).HessianAt H' y := by
  cases q
  exacts [p.smoothAt a, a.imp p.affineAt p.affineAt]

theorem Form.PosAt.smoothAt (a : q.PosAt H x) : q.SmoothAt H x := by
  cases q
  · obtain ⟨n, h, Φ, d, a, e⟩ := a
    exact ⟨n, h, Φ, d, a, e.mono fun _ => And.left⟩
  · exact ⟨a.2, a.1 ▸ a.2⟩

theorem Form.HessianAt.smoothAt (a : q.HessianAt H x) : q.SmoothAt H x := by
  cases q
  exacts [a, a.imp AffineAt.smoothAt AffineAt.smoothAt]

theorem Elem.isRegion_forms {P : Form X → X → Prop} (o : ∀ q x, P q x → ∀ᶠ y in boxes H x, P q y) : IsRegion H {x | ∀ q ∈ c, P q x} :=
  fun x m => c.finite_toSet.eventually_all.2 fun q i => o q x (m q i)

theorem isRegion_smoothForms : IsRegion H {x | ∀ q ∈ c, q.SmoothAt H x} := isRegion_forms fun
  | .hess _, x, a => isRegion_smoothAt x a
  | .mul _ _, x, a => isRegion_smoothAt.inter isRegion_smoothAt x a

theorem isRegion_hessianForms : IsRegion H {x | ∀ q ∈ c, q.HessianAt H x} := isRegion_forms fun
  | .hess _, x, a => isRegion_smoothAt x a
  | .mul _ _, x, a => isRegion_affineAt.inter isRegion_affineAt x a

namespace Elem

abbrev ample (H : Set (X → ℝ≥0∞)) : Filter (Set (X → ℝ≥0∞)) := countableGenerate ((fun h => {S | h ∈ S}) '' H)

end Elem

end QuaternionForms.Walls
