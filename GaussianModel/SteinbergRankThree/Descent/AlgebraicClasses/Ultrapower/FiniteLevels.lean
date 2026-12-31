import GaussianModel.SteinbergRankThree.Descent.BaseChange.Model
import GaussianModel.SteinbergRankThree.Descent.BaseChange.NefAdjoint

noncomputable section

namespace SteinbergRankThree.Descent.Ultra
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hodge Variety Base Surface.Var
open scoped RealInnerProductSpace

variable [Datum] (A : Base 𝔾)

structure Floor where
  stage : A.v.Stage
  finite : ∃ N n, G.toLevel N n ≤ stage.level

instance : Preorder (Floor A) := .lift fun s => OrderDual.toDual s.stage.level

theorem toLevel_le {N M m n} (h : N ∣ M) : G.toLevel M m ≤ G.toLevel N n := Subgroup.map_mono (f := G.toGt) fun _ m => by exact level_le h m

theorem exists_floor (N n) : ∃ s : Floor A, s.stage.level ≤ G.toLevel N n :=
  have ⟨M, m, u⟩ := G.exists_toLevel A.S.nhd_mem
  ⟨⟨A.v.stage (G.toLevel (M * N) (mul_ne_zero m n)) (nhdsSet_mono (toLevel_le (dvd_mul_right ..)) u), _, mul_ne_zero m n, le_rfl⟩,
    toLevel_le (m := mul_ne_zero m n) (dvd_mul_left ..)⟩

instance : Nonempty (Floor A) := (exists_floor A 1 one_ne_zero).nonempty

instance : IsDirectedOrder (Floor A) := ⟨fun ⟨_, N, n, a⟩ ⟨_, M, m, b⟩ => (exists_floor A (N * M) (mul_ne_zero n m)).imp fun _ l =>
  ⟨l.trans ((toLevel_le (dvd_mul_right ..)).trans a), l.trans ((toLevel_le (dvd_mul_left ..)).trans b)⟩⟩

variable {A} {X : Sys A.Ω} {y : A.SurfaceClass}

theorem good_iff : A.Good X ↔ ∀ᶠ s : Floor A in atTop, s.stage.variety.Finite X :=
  ⟨fun ⟨s, f, x⟩ => (eventually_ge_atTop ⟨s, f⟩).mono fun _ l => Stage.finite_of_le l x, fun h => have ⟨s, x⟩ := h.exists; ⟨_, s.finite, x⟩⟩

variable (A) in
def good : Submonoid (Sys A.Ω) where
  carrier := {X | A.Good X}
  one_mem' := good_iff.2 (.of_forall fun _ => .one)
  mul_mem' x y := good_iff.2 (((good_iff.1 x).and (good_iff.1 y)).mono fun _ h => h.1.mul h.2)

namespace Floor
variable (s : Floor A)

theorem le : A.v.tower.level ≤ s.stage.level := bot_le

abbrev incl : Variety.Hom s.stage.variety A.V := Stage.incl s.le

def proj : A.SurfaceClass →L[ℝ] A.SurfaceClass := s.incl.cl.comp s.incl.exists_adjoint.choose

@[simp] theorem proj_H : s.proj A.H = A.H := by
  refine (congrArg s.incl.cl (ext_dot fun X => ?_)).trans (Stage.incl_H s.le)
  rw [ContinuousLinearMap.coe_coe, s.incl.exists_adjoint.choose_spec, Base.H, Surface.Var.H, ← Stage.incl_H s.le, Hom.cl_dot, Stage.scale_incl, one_mul]

end Floor

end SteinbergRankThree.Descent.Ultra
