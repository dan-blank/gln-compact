import GaussianModel.SteinbergRankThree.LineBundles.Product.GradedModules
import GaussianModel.SteinbergRankThree.LineBundles.Curves.TopIntersection.Main
import Mathlib.LinearAlgebra.PiTensorProduct.Generators

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Lam Curves Filter Function

namespace Pieces

variable [Datum] {K : Lin} [Tensor K] [ValuedField K] {M : Weights} {V : Type} [AddCommGroup V] [Module (UnitBallSubring₆ K) V]
  {φ : M.S →+* Module.End (UnitBallSubring₆ K) V} {A B C : Pieces φ} {a b : M.nef} {δ : M.Vert} {n : ℕ}
  {Φ Ψ : M.Vert →+ MultilinearMap ℤ (fun _ : Fin n => M.Λ) ℝ}

variable (A B) in
structure Saturates : Prop where
  flat : A.Flat
  exact : B.Exact
  le : B.obj ≤ A.obj
  inf_le {a b : M.nef} {δ} : 0 ≤ δ → b - a = M.wt δ → A.obj a ⊓ B.obj b ≤ B.obj a

theorem length_modulo (p : 0 ≤ δ) (w : b - a = M.wt δ) (c) :
    ((A.modulo B).quot a b).length c = relLength (A.obj (b + c)) (A.obj (a + c) ⊔ B.obj (b + c)) := by
  obtain ⟨π, s, k, e⟩ := presents_modulo A B
  have m : 1 ∈ M.sec (b - a) := w ▸ M.one_mem_wt p
  have m' : 1 ∈ M.sec ((b + c : M.nef) - (a + c : M.nef)) := by simpa using m
  let f := (((A.modulo B).lower a b).obj c).mkQ ∘ₗ π (b + c)
  have : LinearMap.ker f = (A.obj (a + c) ⊔ B.obj (b + c)).comap (A.obj (b + c)).subtype := by
    ext x
    refine (Submodule.Quotient.mk_eq_zero _).trans ?_
    simp only [NefGradedModule.lower, iSup_pos m]
    refine (s _).exists.trans ?_
    simp only [e m', eq_comm (b := π _ x), ← sub_eq_zero (a := π _ x), ← map_sub, k]
    simp [Submodule.mem_sup, ← eq_sub_iff_add_eq']
  rw [← Bundles.length_quot, ← this]
  exact (len_top_congr (f.quotKerEquivOfSurjective ((Submodule.mkQ_surjective _).comp (s _)))).symm

theorem length_modulo_le (p : 0 ≤ δ) (w : b - a = M.wt δ) (c) : ((A.modulo B).quot a b).length c ≤ (A.mod.quot a b).length c := by
  grw [length_modulo p w, length_quot p w, ← le_sup_left]

namespace Saturates
variable (h : A.Saturates B)
include h

theorem modulo : (A.modulo B).Flat := by
  obtain ⟨π, s, k, e⟩ := presents_modulo A B
  refine ⟨fun a μ n q t x z => ?_, fun {a b δ} p w => (injective_iff_map_eq_zero _).2 ((s _).forall.2 fun x z => ?_),
    fun p w => ne_top_of_le_ne_top (h.flat.mod.finite p w) (length_modulo_le p w _),
    fun p w m a μ l => (h.flat.mod.grows p w m a μ l).imp fun _ g => g.mono fun _ => (length_modulo_le p w _).trans⟩
  · let u : A.mod ⟶ A.modulo B := ⟨π, fun m x => by rw [A.mod_act m, e m]⟩
    have c := u.koszul_comm (a := a) (M.net_mem t)
    obtain ⟨x, rfl⟩ := Surjective.piMap (fun I : Finset (Fin n) => s (a + I.card • μ)) x
    obtain ⟨y, m, d⟩ := (h.flat.exact a μ q t).quot (h.exact a μ q t) (fun _ _ m => h.le _ m) (fun _ _ => (Commute.all ..).map φ) (fun I => (x I).2)
      fun I => A.koszul_mod t a x I ▸ (k _ _).1 ((c x I).trans (congrFun z I))
    refine ⟨fun I => π _ ⟨_, m I⟩, funext fun I => (c _ I).symm.trans (sub_eq_zero.1 ((map_sub ..).symm.trans ((k _ _).2 ?_))).symm⟩
    simpa [A.koszul_mod t] using d I
  · rw [e (w ▸ M.one_mem_wt p), k] at z
    exact (k _ _).2 (h.inf_le p w ⟨x.2, by simpa using z⟩)

theorem length_add (p : 0 ≤ δ) (w : b - a = M.wt δ) (c) :
    ((A.modulo B).quot a b).length c + relLength (B.obj (b + c)) (B.obj (a + c)) = relLength (A.obj (b + c)) (A.obj (a + c)) := by
  have v : ((b + c : M.nef) - (a + c : M.nef) : M.Λ) = M.wt δ := by simpa using w
  rw [length_modulo p w, le_antisymm (le_inf (h.le _) (B.mono p v)) (h.inf_le p v), inf_comm, relLength_inf, sup_comm, ← relLength_sup_eq,
    sup_eq_left.2 (h.le _)]

end Saturates

end SteinbergRankThree.Bundles.Pieces
