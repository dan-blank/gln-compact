import GaussianModel.SteinbergRankThree.Descent.BaseChange.FieldMaps
import GaussianModel.SteinbergRankThree.Descent.BaseChange.NefAdjoint

noncomputable section

namespace SteinbergRankThree.Descent.Base
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety

variable {G : HaarGroup} {A : Base G} {B C E : A.Over} {ι : Type} [Finite ι]

@[simp] theorem act_one (y : A.SurfaceClass) : A.act 1 y = y := by
  rw [act, Variety.Hom.cl_congr (φ' := .id _) fun _ x => A.v.act.one_apply x, Variety.Hom.cl_id]; rfl

theorem act_mul (g h : G) (y : A.SurfaceClass) : A.act (g * h) y = A.act h (A.act g y) := by
  rw [act, Variety.Hom.cl_congr (φ' := (Surface.Var.Map.act A.v h).towerHom.comp (Surface.Var.Map.act A.v g).towerHom)
    fun _ x => A.v.act.mul_apply g h x, Variety.Hom.cl_comp]; rfl

@[simp] theorem act_H (g : G) : A.act g A.H = A.H := (Surface.Var.Map.cl_H ..).trans (one_smul ..)
@[simp] theorem dot_act (g : G) (a b : A.SurfaceClass) : A.act g a ⬝ A.act g b = a ⬝ b := by simp [act]

theorem IsTrue.map {A' : Base G} {y : A.SurfaceClass} (t : A.IsTrue y) (f : A.SurfaceClass →L[ℝ] A'.SurfaceClass) (h : f A.H = A'.H) (d : A'.H ⬝ f y = A.H ⬝ y)
    (n : ∀ {ξ}, Nef ξ → Nef (f ξ)) : A'.IsTrue (f y) :=
  ⟨d.trans t.prim, t.nef.imp fun _ k => by simpa only [map_add, map_sub, map_smul, h] using k.imp n n⟩

theorem IsTrue.act {y : A.SurfaceClass} (t : A.IsTrue y) (g : G) : A.IsTrue (A.act g y) :=
  t.map _ (act_H g) (by rw [← dot_act g _ y, act_H]) (Variety.Hom.nef _)

variable (A) in
def trueClasses : Submodule ℝ A.SurfaceClass where
  carrier := {y | A.IsTrue y}
  zero_mem' := ⟨dot_zero _, 0, by simp [nef_zero]⟩
  add_mem' := fun ⟨p, c, a, b⟩ ⟨q, d, u, v⟩ =>
    ⟨by rw [dot_add, p, q, add_zero], c + d, by convert a.add u using 1; module, by convert b.add v using 1; module⟩
  smul_mem' t y := fun ⟨p, c, a, b⟩ => by
    refine ⟨by rw [dot_smul, p, mul_zero], ?_⟩
    obtain l | l := le_total 0 t
    · exact ⟨t * c, by convert a.smul l using 1; module, by convert b.smul l using 1; module⟩
    · rw [← neg_nonneg] at l
      exact ⟨-t * c, by convert b.smul l using 1; module, by convert a.smul l using 1; module⟩

namespace Over.Hom

variable (f : B.Hom C) (g : C.Hom E)

theorem emb_ext {Ω : Lin} [Tensor Ω] (σ τ : PartialFieldEmb B.v.field Ω) (const : ∀ {ι : Type} [Finite ι] (X : B.k.Sub ι), σ (B.const X) = τ (B.const X))
    (K : ∀ T ∈ A.v.frames, ∀ ψ, σ ((B.ground.frame T).K B.v.pt ψ) = τ ((B.ground.frame T).K B.v.pt ψ)) {X : B.Ω.Sub ι} (x : B.v.field X) : σ X = τ X :=
  PartialFieldEmb.ext_adjoin σ τ (fun _ c => by obtain ⟨X, -, rfl⟩ := B.const_eq.le c; exact const X)
    (fun ⟨⟨_, m⟩, ψ⟩ => by obtain ⟨T, t, rfl⟩ := B.frames_eq.le m; exact K T t ψ) x

theorem fn_comp {X : B.Ω.Sub ι} (x : B.v.field X) : (g.comp f).fn.emb X = g.fn.emb (f.fn.emb X) :=
  emb_ext _ (f.fn.towerHom.compEmb g.fn.towerHom) (fun _ => show _ = g.fn.emb (f.fn.emb _) by simp)
    (fun _ m _ => show _ = g.fn.emb (f.fn.emb _) by simp only [fn_K _ m]) x

theorem fn_id {X : B.Ω.Sub ι} (x : B.v.field X) : B.id.fn.emb X = X := emb_ext _ (.refl _) B.id.fn_const (fun _ => B.id.fn_K) x

def cl : B.SurfaceClass →L[ℝ] C.SurfaceClass := f.fn.towerHom.cl

theorem finite {X} (x : B.V.Finite X) : C.V.Finite (f.sys X) := f.fn.towerHom.finite x
theorem cl_cls {X} (x : B.V.Finite X) : f.cl (B.V.cls X) = C.V.cls (f.sys X) := f.fn.towerHom.cl_cls x
theorem nef {ξ : B.SurfaceClass} (n : Nef ξ) : Nef (f.cl ξ) := f.fn.towerHom.nef n
@[simp] theorem cl_H : f.cl B.H = C.H := (Surface.Var.Map.cl_H ..).trans (one_smul ..)
@[simp] theorem dot_cl (a b : B.SurfaceClass) : f.cl a ⬝ f.cl b = a ⬝ b := by simp [cl]

@[simp] theorem cl_comp (y : B.SurfaceClass) : (g.comp f).cl y = g.cl (f.cl y) := by
  rw [cl, Variety.Hom.cl_congr (φ := (g.comp f).fn.towerHom) (φ' := g.fn.towerHom.comp f.fn.towerHom) fun _ => f.fn_comp g, Variety.Hom.cl_comp]; rfl

@[simp] theorem cl_id (y : B.SurfaceClass) : B.id.cl y = y := by
  rw [cl, Variety.Hom.cl_congr (φ' := .id _) fun _ => fn_id, Variety.Hom.cl_id]; rfl

theorem exists_proj : ∃ p : C.SurfaceClass →L[ℝ] B.SurfaceClass, ∀ y a, p y ⬝ a = y ⬝ f.cl a := f.fn.towerHom.exists_adjoint

def proj : C.SurfaceClass →L[ℝ] B.SurfaceClass := f.exists_proj.choose

theorem proj_dot (y a) : f.proj y ⬝ a = y ⬝ f.cl a := f.exists_proj.choose_spec y a
@[simp] theorem proj_cl (y : B.SurfaceClass) : f.proj (f.cl y) = y := ext_dot fun _ => by rw [proj_dot, dot_cl]

end Over.Hom
end SteinbergRankThree.Descent.Base
