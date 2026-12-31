import GaussianModel.FormsAsCovers.Bounds.FlatModules.Main
import GaussianModel.FormsAsCovers.HallTheorem.Gluing.RingActions
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.Logic.Small.Set

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Bound.Flat
open CategoryTheory Limits RamanujanBound Filter Hall
open scoped ModuleCat.Algebra

variable {Λ : Type} [Ring Λ] {V V' : Values} {D E : Type*} [Category D] [Abelian D] [Category E] [Abelian E]

variable (Λ D) in
structure Act where
  X : D
  ρ : Λ →+* End X

namespace Act

abbrev map (A : Act Λ D) (F : D ⥤ E) [F.Additive] : Act Λ E := ⟨_, mapAction A.ρ F⟩

def Short (A B Q : Act Λ D) : Prop := ∃ (f : A.X ⟶ B.X) (g : B.X ⟶ Q.X) (w : _), (ShortComplex.mk f g w).ShortExact ∧
  (∀ a, act A.ρ a ≫ f = f ≫ act B.ρ a) ∧ ∀ a, act B.ρ a ≫ g = g ≫ act Q.ρ a

theorem Short.map {A B Q : Act Λ D} (h : A.Short B Q) (F : D ⥤ E) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    (A.map F).Short (B.map F) (Q.map F) :=
  let ⟨f, g, _, e, p, q⟩ := h
  ⟨F.map f, F.map g, _, e.map_of_exact F, fun a => by simp only [act_mapAction, ← F.map_comp, p],
    fun a => by simp only [act_mapAction, ← F.map_comp, q]⟩

theorem exists_copies.{u, v} {D : Type u} [Category.{v} D] [Abelian D] [SemiLength D] [Linear ℚ D] {I J : Type} {X : I → D}
    (φ : J → Σ i j, X i ⟶ X j) :
    ∃ (C : LenCat ℚ) (Y : I → C) (R : ∀ {i j}, (X i ⟶ X j) → (Y i ⟶ Y j) → Prop), (∀ x, ∃ u, R (φ x).2.2 u) ∧ (∀ i, R (𝟙 (X i)) (𝟙 _)) ∧
      (∀ {i j k} {f : X i ⟶ X j} {g : X j ⟶ X k} {u v}, R f u → R g v → R (f ≫ g) (u ≫ v)) ∧
      (∀ {i j} {f g : X i ⟶ X j} {u v}, R f u → R g v → R (f - g) (u - v)) ∧ ∀ {i j} {f : X i ⟶ X j} {u}, R f u → rank u = rank f := by
  let s (i j) := {f : X i ⟶ X j // ⟨i, j, f⟩ ∈ Set.range φ}
  have small (i j) : Small.{0} (s i j) := small_of_injective (f := fun f => (⟨_, f.2⟩ : Set.range φ)) fun _ _ h => Subtype.ext (by simpa using h)
  let _ : Quiver.{0} I := ⟨fun i j => Shrink.{0} (s i j)⟩
  let P := ULiftHom.{v} (ULift.{u} (Paths I))
  let _ : Category (ULift.{u} (Paths I)) := uliftCategory _
  let F := Free.lift (C := P) ℚ (ULiftHom.down ⋙ ULift.downFunctor ⋙ Paths.lift (V := I) (C := D) ⟨X, fun f => ((equivShrink (s _ _)).symm f).1⟩)
  have : Small.{0} (Free ℚ P) := small_of_injective (α := ULift.{u} I) ULift.down_injective
  have : LocallySmall.{0} (Free ℚ P) := ⟨fun (a b : P) => small_of_injective (α := (a ⟶ b) →₀ ℚ) (f := fun f p => f ⟨p⟩)
    fun _ _ h => Finsupp.ext fun p => congrFun h p.down⟩
  obtain ⟨C, G, _, _, same⟩ := exists_shrink ℚ F
  let o (i : I) : Free ℚ P := ULift.up i
  refine ⟨C, fun i => G.obj (o i), fun {i j} f u => ∃ p : o i ⟶ o j, F.map p = f ∧ G.map p = u, fun x => ?_,
    fun i => ⟨_, F.map_id (o i), G.map_id _⟩, ?_, ?_, ?_⟩
  · refine ⟨_, Finsupp.single ⟨Quiver.Hom.toPath (V := I) (equivShrink (s _ _) ⟨(φ x).2.2, x, rfl⟩)⟩ 1, ?_, rfl⟩
    rw [Free.lift_map_single, one_smul]
    exact (Category.id_comp _).trans (congrArg Subtype.val (Equiv.symm_apply_apply ..))
  · rintro i j k _ _ _ _ ⟨p, rfl, rfl⟩ ⟨q, rfl, rfl⟩; exact ⟨_, F.map_comp p q, G.map_comp p q⟩
  · rintro i j _ _ _ _ ⟨p, rfl, rfl⟩ ⟨q, rfl, rfl⟩; exact ⟨_, F.map_sub, G.map_sub⟩
  · rintro i j _ _ ⟨p, rfl, rfl⟩; exact same p

end Act

namespace Mod
variable {W B : Mod Λ V} {K X Q : Mod Λ V'}

def toAct (W : Mod Λ V) : Act Λ (BigLength.finite V.R).FullSubcategory where
  X := ⟨.of _ W.M, W.finite.lt_top⟩
  ρ := { toFun a := ObjectProperty.homMk (ModuleCat.ofHom (W.act a)), map_one' := by rw [map_one]; rfl, map_mul' _ _ := by rw [map_mul]; rfl
         map_zero' := by rw [map_zero]; rfl, map_add' _ _ := by rw [map_add]; rfl }

end Mod

end FormsAsCovers.Bound.Flat
