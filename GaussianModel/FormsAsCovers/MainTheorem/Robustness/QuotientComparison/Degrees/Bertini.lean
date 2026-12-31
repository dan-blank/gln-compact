import GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Relations.PolytopeVertices
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Defs
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.Base.Poles
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.DeepBoxModulus

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Degrees
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology Summit.Prime
open Grand.Limit (Divisors IsConvex)
open Products.Lat (unit unit_mem)
open Robustness.Link.Wide (Cone OnBase rationals)
variable {B : Ground} {P ι K : Type} [Divisors P] [OpField K] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter}
  {𝓑 : ∀ n, Submodule ℚ (X.E n)} {a b u Z : Deg H} {n : Deg H → ℕ}
local notation "𝐡" => FormsAsCovers.Tests.Space.polar H

abbrev lower (C : Cone K Y.all n) (c : IsConvex a.1) : Cone K X.self.all fun g => n (g + a) :=
  ⟨fun g h s => C.act (g + a) (h + a) (Diagonal.PartialClassEmbedding.ground Y s),
    fun p q x y => by rw [map_add]; exact C.add (p.add c) (q.add c) (by simpa using Diagonal.PartialClassEmbedding.ground_mem Y x) (by simpa using Diagonal.PartialClassEmbedding.ground_mem Y y),
    fun p q r x y => by rw [map_mul]; exact C.mul (p.add c) (q.add c) (r.add c) (by simpa using Diagonal.PartialClassEmbedding.ground_mem Y x) (by simpa using Diagonal.PartialClassEmbedding.ground_mem Y y)⟩

theorem ground_fixed (f) : Diagonal.PartialClassEmbedding.ground Y (Summit.Transport.fixed X.self f) = Summit.Transport.fixed Y f := funext fun _ => UltraPower.map_mk ..

theorem isFlat_lower {C : Cone K Y.all n} (h : C.IsFlat 𝓑 (.id Y.Ring)) (c : IsConvex a.1) : (lower C c).IsFlat 𝓑 (.id X.self.Ring) := by
  have eq (g) : (lower C c).dim g = C.dim (g + a) := by simp [Cone.dim]
  refine ⟨fun {_ r _ Q g} v am small => ?_, fun {g _} p z => (h.thick (a := g + a) (p.add c) z).mono fun _ k => ?_⟩ <;> simp only [eq, Cone.Separates, map_one]
  · obtain ⟨x, y⟩ := h.step (a := g + a) v (am.imp fun _ => .imp_right fun k => (IsConvex.add k c).congr fun _ => by dsimp; ring) (by rw [add_sub_right_comm]; exact small.add c)
    have move {b b'} (e : b = b') {s w} (z : (C.act (g + a) b s).mulVec w = 0) : (C.act (g + a) b' s).mulVec w = 0 := e ▸ z
    exact ⟨(congrArg C.dim (add_right_comm ..)).trans x, fun w m z => y w m fun j => move (add_right_comm g Q a) (by simpa only [unit, RingHom.id_apply, ground_fixed] using z j)⟩
  rwa [add_right_comm]

end FormsAsCovers.Summit.Robustness.Degrees
