import GaussianModel.Foundations.Lines.Isomorphisms.Graphs
import GaussianModel.Foundations.Lines.Isomorphisms.StraightGraph
import GaussianModel.Foundations.Sites.PermutationStableClasses

namespace GaussianFoundations.Lines
open Galois Isom Flags
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {A A' B : Flags Ω} {S : Space Ω} {a : ℝ} {L : ℝ → (A.space.tens A'.space).Sub}
  {φ : A.space.Sub → B.space.Sub}

namespace Isom

theorem carries_act (g : A.Iso A') : Carries 1 (A.times g.S) (A'.times g.S') (act g.iso) :=
  ⟨acts_act _, funext fun t => ((takes_iff _).1 (g.deg t)).symm, funext fun t => ((takes_iff _).1 (g.x t)).symm,
    funext fun t => ((takes_iff _).1 (g.m t)).symm⟩

theorem Carries.exists_graph (c : Carries a A B φ) (g : A.IsGraph A' L) :
    ∃ M, B.IsGraph A' M ∧ ∀ u v, Flags.Box M (fun t => φ (u t)) v ↔ Flags.Box L u v :=
  let ⟨_, h⟩ := c.tens (.refl A'.space); ⟨_, h.isGraph c (.refl A') g, fun _ _ => h.box c.toScaled (.refl _)⟩

theorem IsTens.exists_point {Φ D} (h : IsTens a a φ φ Φ) (c : Scaled a φ) (t : B.IsTripod) (u : B.unit = a * A.unit) (g : A.IsGraph A D)
    (g' : B.IsGraph B fun t => Φ (D t)) (z : A.Point) : ∃ w : B.Point, w.step = fun t => φ (z.step t) :=
  ⟨⟨_, c.flag z.flag, fun p => by rw [c.corank, z.corank p, u, mul_assoc, ENNReal.ofReal_mul c.pos.le],
    fun k => g'.unique t t k ▸ (h.box c c).2 (z.box g)⟩, rfl⟩

theorem Carries.exists_point [A.IsLine] [B.IsLine] (c : Carries a A B φ) (z : A.Point) : ∃ w : B.Point, w.step = fun t => φ (z.step t) :=
  let ⟨_, d⟩ := IsLine.diagonal (A := A); let ⟨_, h⟩ := c.tens c.toActs
  h.exists_point c.toScaled IsLine.tripod c.unit d.1 (h.isGraph c c d.1) z

end Isom

theorem Space.HasRank.pos (h : S.HasRank a) : 0 < a :=
  have := h.1.nontrivial
  ENNReal.ofReal_pos.1 (h.2 ▸ pos_iff_ne_zero.2 (by simp))

namespace Flags

theorem StrictlyIsomorphic.isomorphic : StrictlyIsomorphic A A' → Isomorphic A A' := fun ⟨_, _, _, j, g, _⟩ => ⟨_, _, _, j, ⟨g⟩⟩

theorem IsStraightGraph.isomorphic (g : IsStraightGraph A A' L) (rich : (⊤ : SubField Ω).Rich) (h : A.IsTripod) (h' : A'.IsTripod) :
    StrictlyIsomorphic A A' :=
  isomorphic_of_shifts rich h h' (fun δ _ => (remainder h h' g.1 δ).1) (fun δ _ => (remainder h h' g.1 δ).2) fun δ _ =>
    (remainder (isTripod_flip h) (isTripod_flip h') (isGraph_flip h h' g) δ).2

variable [A.IsLine] [A'.IsLine]

theorem Iso.exists_graph (g : Iso A A') :
    ∃ L, IsGraph A' A L ∧ ∀ (z : A.Point) (z' : A'.Point), g.Takes z.step z'.step ↔ Box L z'.step z.step := by
  have := isLine_times A g.spectators.1; have := isLine_times A' g.spectators.2
  have c := carries_times g.spectators.1 A; have c' := carries_times g.spectators.2 A'
  obtain ⟨D, d, -⟩ := IsLine.diagonal (A := A)
  obtain ⟨_, g₁, b₁⟩ := c.exists_graph d
  obtain ⟨_, g₂, b₂⟩ := (carries_act g).exists_graph g₁
  obtain ⟨L, l⟩ := (hasGraph_times A' g.spectators.2).symm.trans ⟨_, g₂⟩
  obtain ⟨_, g₃, b₃⟩ := c'.exists_graph l
  obtain rfl := g₂.unique IsLine.tripod IsLine.tripod g₃
  obtain ⟨e, box⟩ := exists_equiv g₂
  refine ⟨L, l, fun z z' => ?_⟩
  obtain ⟨u, s⟩ := c.exists_point z
  obtain ⟨v, t⟩ := (carries_act g).exists_point u
  obtain ⟨w, r⟩ := c'.exists_point z'
  have : e v = z := by rw [← box, t, b₂, s, b₁]; exact z.box d
  rw [← b₃, ← r, box]; conv_rhs => rw [← this, e.apply_eq_iff_eq, eq_comm]
  simp only [Point.ext_iff, t, s, r, funext_iff, Map.Takes, takes_iff]

theorem Isomorphic.hasGraph : Isomorphic A A' → HasGraph A A' := fun ⟨_, _, _, j, ⟨g⟩⟩ =>
  ((hasGraph_map j IsLine.tripod IsLine.tripod).1 (g.exists_graph.imp fun _ => And.left)).symm

theorem HasGraph.strict (h : HasGraph A A') (rich : (⊤ : SubField Ω).Rich) : StrictlyIsomorphic A A' :=
  h.choose_spec.isStraightGraph.isomorphic rich IsLine.tripod IsLine.tripod

theorem HasGraph.isomorphic (h : HasGraph A A') (rich : (⊤ : SubField Ω).Rich) : Isomorphic A A' := (h.strict rich).isomorphic

end Flags
end GaussianFoundations.Lines
