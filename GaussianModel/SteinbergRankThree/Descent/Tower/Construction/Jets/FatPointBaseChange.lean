import GaussianModel.RankTwo.Multipliers.Jets.BaseChange
import GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.IdealSectionCount

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Equiv

variable {K L M : Ground} {N A : (Fun K.k).Sub Unit} {Λ : ℝ}

open Jets

namespace MovingFatPoint
variable {O : Origin₃ K} {B : Ball} {u : ℕ → ℕ} (T : MovingFatPoint O B u) (f : K.Hom L) {X : ℕ → Sys (Fun K.k)}

attribute [mk_iff] Serves Line

@[simps] def copy (g : ℕ → Perm Site) : MovingFatPoint O B u where
  small := T.small
  top := T.top
  frame := T.frame
  probe n := (T.probe n).copy (g n)
  eq n := by simpa using T.eq n
  generates z := by simpa [-SitedFieldEmbedding.subsystemMap_subsys] using T.generates z
  vanishes z := by simpa using T.vanishes z

@[simp] theorem mass_copy (g) : (T.copy g).mass = T.mass := by ext; simp [mass]

theorem jets_copy (x : (K.scaled u).Over X) (g) : ∀ᶠ n in hyperfilter ℕ, (T.copy g).jets X n = T.jets X n := x.mono fun _ x => Probe.jets_copy _ x.source _

variable {T} in
theorem Serves.copy (x : T.Serves X) (g) : (T.copy g).Serves X :=
  ⟨x.rational, by simpa using x.hull, x.rank.congr' <| (T.jets_copy x.rational.over g).mono fun _ e => by simp [e]⟩

@[simps] def map : MovingFatPoint (O.map f) B u where
  small := T.small.map f
  top := T.top
  frame := T.frame.map (changes f u)
  probe n := (T.probe n).map f
  eq n := by simpa [Origin₃.prod_map] using congrArg (Fun.map f.emb).sysMap (T.eq n)
  generates z := by
    rw [← T.generates (z.restrict f), ← O.error_restrict]
    · simp [Centre.restrict, Balls.map_comp]
    · exact .of_forall fun n => by simpa only [SitedFieldEmbedding.subsystemMap_subsys] using! (((T.probe n).map f).map z.toHom).isOver
  vanishes z := by
    rw [← T.vanishes (z.restrict f), ← O.error_restrict]
    · congr with n
      rw [z.freeze_subsystemClassMk ((T.probe n).map f).ideal_mem, Centre.freeze_subsystemClassMk _ (T.probe n).ideal_mem]
      simp [Centre.restrict, Balls.map_comp]
    · refine .of_forall fun n => ?_
      let p := (T.probe n).map f
      beta_reduce
      rw [z.freeze_subsystemClassMk p.ideal_mem]
      exact Ground.Moving.isOver ⟨p.ideal_mem, p.source_mem, p.kernel_mem, p.ideal_le⟩ z (p.pos.trans_le (excess_mono₃ p.part_le le_rfl))

@[simp] theorem mass_map : (T.map f).mass = T.mass := by ext; simp [mass, T.small.proper.weight_map]

variable {f} {g : L.Hom M} {h : K.Hom M} (e : g.comp f = h) {X : ℕ → Sys (Fun L.k)}
include e

end MovingFatPoint
end RankTwoForms
