import GaussianModel.FormsAsCovers.SheafTests.Complexes.Gluing
import GaussianModel.Ramanujan.Stability.FiniteSize
import GaussianModel.FormsAsCovers.SheafTests.Complexes.CutPolynomialGrowth

noncomputable section

namespace FormsAsCovers.Infinity

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Tests Tests.Mods Real
open RamanujanBound.Descent (cone toCone tri_cone)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {y z : Form 𝒜} {X Y : 𝔸.Mod R}

theorem exists_cone (u : X ⟶ Y) (k : Kills z (𝟙 Y.obj)) :
    ∃ (O : 𝔸.Mod R) (i : (tw (-z.g)).obj X ⟶ X) (p : X ⟶ O), IsTri i p ∧ i ≫ u = 0 ∧ Kills (z * z) (𝟙 O.obj) := by
  let e := 𝔸.twistAdd R (-z.g) z.g 0 (neg_add_cancel _) ≪≫ 𝔸.twistZero R
  let f := ((𝔸.twist R (-z.g)).obj X.obj).times z.cen z.g
  let i : (tw (-z.g)).obj X ⟶ X := ObjectProperty.homMk (f ≫ e.hom.app X.obj)
  obtain ⟨O, p, t⟩ := IsTri.cone i
  refine ⟨O, i, p, t, ObjectProperty.hom_ext _ ?_, ?_⟩
  · have a := e.hom.naturality u.hom
    have b : Kills z ((𝔸.twist R (-z.g)).map u.hom) := kills_twist.2 k.tgt
    rw [Kills, comp_times] at b
    change (f ≫ e.hom.app X.obj) ≫ (𝟭 _).map u.hom = 0
    rw [Category.assoc, ← a, ← Category.assoc]
    exact (congrArg (· ≫ e.hom.app Y.obj) b).trans zero_comp
  · have t' : IsTri f (e.hom.app X.obj ≫ p.hom) := (t.map (isFin _).ι).of_iso (.refl _) (e.app X.obj).symm (.refl _)
      (by change (f ≫ e.hom.app X.obj) ≫ e.inv.app X.obj = 𝟙 _ ≫ f; rw [Category.assoc, e.hom_inv_id_app]; simp)
      (by change p.hom ≫ 𝟙 _ = e.inv.app X.obj ≫ e.hom.app X.obj ≫ p.hom; rw [e.inv_hom_id_app_assoc]; simp)
    exact kills_iso ((tri_cone f).cone_unique t').choose (Mods.kills_cone ..)

variable [Module ℝ G] (A : Ample 𝔸) {x : ℕ}

variable {A} {σ : Stability (𝔸.Mod R)} {c θ : ℝ}

end FormsAsCovers.Infinity
