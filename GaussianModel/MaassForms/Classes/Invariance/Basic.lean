import GaussianModel.MaassForms.Classes.Invariance.Defs
import GaussianModel.MaassForms.Classes.Invariance.SubsystemExcess
import GaussianModel.MaassForms.Curve.Ideals
import GaussianModel.MaassForms.Classes.Invariance.EffectiveClasses
import GaussianModel.MaassForms.Classes.FixedSystems.Degree

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Filter Topology Varieties Function

theorem Invariance.incl_map {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {k F : SubField Ω} {k' : SubField Ω'} {X Y : Sys Ω} {ε} (h : Sys.Incl k ε X Y)
    (σ : PartialFieldEmb F Ω') (le : k ≤ F) (into : ∀ K : Ω.Sub Unit, k K → k' (σ K)) (x : X.Over k F) (y : Y.Over k F) :
    Sys.Incl k' ε (X.map σ.toPPoint) (Y.map σ.toPPoint) := by
  obtain ⟨Q, N, A, M, B, q, z, e, rfl, l, d, s⟩ := h
  have o : (sys Q ⊥).Over k F := Sys.over_const q z
  obtain ⟨n, a, -⟩ := Sys.over_sys.1 (e ▸ x.mul o); obtain ⟨m, b, -⟩ := Sys.over_sys.1 y
  have n := le n; have m := le m
  refine ⟨σ Q, σ N, σ A, σ M, σ B, into _ q, by rwa [Ne, ← rk_eq_zero, σ.rk_eq (le q), rk_eq_zero], ?_, (Sys.map_sys σ.toPPoint m b).symm, σ.mono n m l, ?_⟩
  · simpa [Sys.map_mul _ le x o, Sys.map_sys, n, a, le q] using congrArg (Sys.map σ.toPPoint) e
  rw [Sys.rank_map σ le y, ← σ.map_inf n a, ← σ.map_inf n b, ← σ.map_sup n b, σ.dist_eq (F.inf n a) (F.inf n b), σ.exc_apply_apply m (F.sup n b)]
  exact ⟨d, s⟩

namespace Products
variable {I : Type} {Ω Ω' : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] [∀ n, Tensor (Ω' n)] [∀ n, Complete (Ω' n)] {ι ι' κ α : Type}
  [Fintype ι] [Fintype ι'] [Fintype κ] {𝓥 : Products Ω ι} {𝓦 : Products Ω' ι'} {e : ι ↪ ι'} {s a : ι → ℝ} {X Y : ∀ n, Sys (Ω n)} {R : Set ι} {i : ι}

namespace Hom
variable (f : 𝓥.Hom 𝓦 e s)
include f

theorem eventually {p : I → Prop} (h : ∀ᶠ n in 𝓥.𝒰, p n) : ∀ᶠ n in 𝓦.𝒰, p n := f.filter_eq ▸ h

theorem pos (i) : 0 < s i :=
  let n := (nonempty_of_neBot (𝓥.𝒰 : Filter I)).some
  pos_of_mul_pos_left (f.scale_eq n i ▸ mul_pos ((f.term n).pos i) (𝓥.unit_pos n)) (𝓦.unit_pos n).le

def rescale (k : I → ℕ) : (𝓥.scale k).Hom (𝓦.scale k) e s := ⟨f.term, f.filter_eq, fun n i => by simp [← mul_assoc, f.scale_eq]⟩

@[simp] theorem rescale_sys (k) : (f.rescale k).sys = f.sys := rfl

@[simp] theorem sys_one : f.sys 1 = 1 := funext fun n => (f.term n).sys_one

theorem incl (h : 𝓥.out.Incl X Y) (x : 𝓥.out.Over X) (y : 𝓥.out.Over Y) : 𝓦.out.Incl (f.sys X) (f.sys Y) := fun ε p => f.eventually <| by
  filter_upwards [h ε p, x, y] with n h using Invariance.incl_map h (f.term n).emb (Product.const_le _) fun _ => (f.term n).const

end Hom

variable (𝓥) in
abbrev overOthers (t : κ ↪ ι) : Products Ω κ := 𝓥.on fun n => (𝓥.term n).fibre t

end Products
end Maass
