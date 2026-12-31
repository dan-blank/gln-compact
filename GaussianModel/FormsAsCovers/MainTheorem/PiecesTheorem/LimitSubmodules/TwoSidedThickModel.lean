import GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Saturation

noncomputable section
namespace FormsAsCovers.Summit.Model.Over
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology RamanujanBound RamanujanBound.Axes
open scoped ENNReal

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M N : Y.Mod H} {a b v : Deg H} {w ε : ℝ}

local notation "𝐡" => Tests.Space.polar H

def IsSlight (M : Y.Mod H) : Prop := ∀ a : Deg H, Tendsto (fun t : _ × _ × _ => loss M (t.1 + a) (t.2.1 + a) t.2.2) (Y.slight H) (𝓝 0)

structure IsTaut (M : Y.Mod H) : Prop extends IsPlain M where
  slight : IsSlight M

namespace IsTaut
variable (h : IsTaut M)
include h

theorem loss_eq (a b s) : loss M a b s = dim M a + dim M b - 2 * reach M a b s := Over.loss_eq (h.isOver a).finite (h.isOver b).finite

theorem thick : AreUniformlyThick tripleUltrafilter.1 fun _ => M := fun a _ p => (hasBasis_slight.eventually_iff.1 ((h.slight a).eventually_le_const p)).imp fun δ ⟨z, k⟩ =>
  ⟨z, .of_forall fun _ θ o t m n => by
    convert @k ((-θ) • 𝐡, (0 : ℝ) • 𝐡, t) ⟨slight_smul (by grind), slight_smul (by grind), by simpa using! m, n⟩ using 2 <;> dsimp only <;> module⟩

theorem eventually (a : Deg H) (c : IsConvex v.1) (p : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝[>] 0, Kernels M a (θ • v) ε ∧ |dim M (a + θ • v) - dim M a| ≤ ε := by
  obtain ⟨δ, z, k⟩ := hasBasis_slight.eventually_iff.1 ((h.slight a).eventually_le_const p)
  filter_upwards [self_mem_nhdsWithin, eventually_slight v z] with θ (pos : 0 < θ) small
  replace k (s) (m : s ∈ Y.all.sec ↑(θ • v)) (u : IsUnit s) :=
    @k ((0 : ℝ) • 𝐡, θ • v, s) ⟨slight_smul (by grind), small, by simpa using! m, by simpa [isUnit_iff_rank.1 (u.map Y.fn)] using z.le⟩
  simp only [show (0 : ℝ) • 𝐡 + a = a by module, add_comm (θ • v) a, h.loss_eq] at k
  have l (s) := And.intro (reach_le_left (b := a + θ • v) (s := s) (h.isOver a).finite) (reach_le_right (a := a) (s := s) (h.isOver (a + θ • v)).finite)
  obtain ⟨s, m, u⟩ := Y.exists_central (Divisors.smul_mem pos.le c)
  exact ⟨fun s m u => by linarith [k s m u, (l s).2], abs_le.2 (by constructor <;> linarith [k s m u, (l s).1, (l s).2])⟩

theorem steady (a) : IsSteady M a := ⟨h.1, fun a _ p => (h.eventually a (v := 𝐡) H.2 p).mono fun _ => And.left,
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ p => (h.eventually a (v := 𝐡) H.2 p).mono fun _ => And.right⟩

theorem of_reach (p : IsPlain N) (e : ∀ a b s, reach N a b s = w * reach M a b s) : IsTaut N := ⟨p, fun a => (mul_zero w ▸ (h.slight a).const_mul w).congr fun _ => by
  simp only [h.loss_eq, Over.loss_eq (p.isOver _).finite (p.isOver _).finite, ← reach_one, e]; ring⟩

end FormsAsCovers.Summit.Model.Over.IsTaut
