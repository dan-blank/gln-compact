import GaussianModel.FormsAsCovers.SheafTests.Complexes.Limit.ComplexLimits
import GaussianModel.FormsAsCovers.SheafTests.Complexes.CutMassBound
import GaussianModel.FormsAsCovers.Bounds.Lift.NaturalTests
import GaussianModel.AllRanks.Complexes.ExactFunctorLength

noncomputable section
namespace FormsAsCovers.Tests.Limit
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp nine)
open Mods Filter Topology Real
open scoped NNReal
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r}

def Filtered {R : Type} [Ring R] [BigLength R] (Q : 𝔸.Mod R → Prop) : ℕ → (ℕ → Form 𝒜) → 𝔸.Mod R → Prop
  | 0, _, X => IsZero X ∧ Q X
  | k + 1, y, X => ∃ L I, IsExt L X I ∧ Q L ∧ Kills (y 0) (𝟙 L.obj) ∧ Filtered Q k (fun i => y (i + 1)) I

variable (t : ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], 𝔸.Mod R → ℝ) (Y : Form 𝒜)

def IsDegree (y : Form 𝒜) : Prop := ∃ f : G →₀ ℝ, ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (E : 𝔸.Mod R), Nil y E.obj →
  Nil Y E.obj ∧ t R E = f.sum fun a x => x * E.obj.chi a

def AddsOn : Prop := ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] ⦃E F K : 𝔸.Mod R⦄, IsExt E F K → Nil Y E.obj → Nil Y K.obj → t R F = t R E + t R K

variable {t Y} {I : Type} {R : I → Type} [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)] {U : Ultrafilter I} {c : I → ℝ≥0}

theorem Tends.test (add : AddsOn t Y) {Q : ∀ i, 𝔸.Mod (R i) → Prop} {b : ℝ} (l : ∀ᶠ i in U, ∀ E, Q i E → c i * ‖E‖ ≤ b)
    (d : ∀ a, ∃ n : ℕ, ∀ i E, Q i E → ∀ j : ℤ, n < |j| → E.obj.hl a j = 0) {k : ℕ} {y : ℕ → Form 𝒜} (deg : ∀ i, IsDegree t Y (y i))
    {E : ∀ i, 𝔸.Mod (R i)} {N : ∀ L : Lim R U c, 𝔸.Large L.S} (h : Tends (fun i => (E i).obj) N) (f : ∀ i, Filtered (Q i) k y (E i)) :
    ∀ᶠ L in big R U c, (∀ i, Nil Y (E i).obj) ∧ Nil Y (N L) ∧ ∃ f, Tendsto (fun i => c i * t _ (E i)) U (𝓝 (t _ ⟨N L, f⟩)) := by
  have one {y} (deg : IsDegree t Y y) {E : ∀ i, 𝔸.Mod (R i)} {N : ∀ L : Lim R U c, 𝔸.Large L.S} (h : Tends (fun i => (E i).obj) N) (q : ∀ i, Q i (E i))
      (k : ∀ i, Kills y (𝟙 (E i).obj)) : ∀ᶠ L in big R U c, (∀ i, Nil Y (E i).obj) ∧ Nil Y (N L) ∧ ∃ f, Tendsto (fun i => c i * t _ (E i)) U (𝓝 (t _ ⟨N L, f⟩)) := by
    obtain ⟨g, e⟩ := deg
    filter_upwards [h.kills k, h.chi (l.mono fun i l => l _ (q i)) fun a => (d a).imp fun _ z i => z i _ (q i)] with L n ⟨f, χ⟩
    have u i := e _ _ (nil_of_kills (k i))
    have v := e _ ⟨_, f⟩ (nil_of_kills n)
    refine ⟨fun i => (u i).1, v.1, f, ?_⟩
    simp only [(u _).2, v.2, Finsupp.mul_sum]
    exact tendsto_finsetSum _ fun a _ => ((χ a).const_mul _).congr fun _ => mul_left_comm ..
  induction k generalizing y E N with
  | zero => exact one (deg 0) h (fun i => (f i).2) fun i => (FinPart.isZero_iff.1 (f i).1).eq_of_src ..
  | succ k ih =>
    choose A C e q n f using f
    obtain ⟨_, _, u, v, w⟩ := h.ext fun i => FinPart.isExt_iff.1 (e i)
    filter_upwards [w, one (deg 0) u q n, ih (fun _ => deg _) v f] with L w ⟨a, a', f, x⟩ ⟨b, b', g, y⟩
    refine ⟨fun i => .ext (FinPart.isExt_iff.1 (e i)) (a i) (b i), .ext w a' b', w.fin₂ f g, ?_⟩
    rw [@add _ _ _ _ ⟨_, f⟩ ⟨_, w.fin₂ f g⟩ ⟨_, g⟩ (FinPart.isExt_iff.2 w) a' b']
    exact (x.add y).congr fun i => by rw [add _ (e i) (a i) (b i), mul_add]

variable [NeZero r] [Module ℝ G] (A : Ample 𝔸) {n₀ : ℕ} (reg : RegularFrom 𝔸 n₀)
include A reg

theorem fineAxes : Grand.FineAxes 𝔸 := ⟨NeZero.ne r, fun g => by
  obtain ⟨x, h⟩ := A.absorbs (-g)
  obtain ⟨s, d, k⟩ := A.sections (A.mono h (Nat.le_ceil x))
  refine ⟨⌈x⌉₊, fun i => (k i).imp fun _ e => Ideal.span_mono (Set.range_subset_iff.2 fun j => ?_) e⟩
  exact ⟨by simpa [d, Nat.cast_smul_eq_nsmul, add_comm] using (s j).mem, (s j).central⟩, eventually_atTop.2 ⟨n₀, reg⟩⟩

end FormsAsCovers.Tests.Limit
