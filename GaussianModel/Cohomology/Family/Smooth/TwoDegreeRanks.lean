import GaussianModel.Cohomology.Family.Smooth.LinearPresentation
import GaussianModel.Cohomology.Family.Smooth.Free

noncomputable section
namespace GaussianCohomology.Family.Smooth
open Finset Function CategoryTheory Limits RamanujanBound Matrix
open GaussianFoundations (Site)
open GaussianFoundations.Laurent (OpField)
open FormsAsCovers.Hall.Angles.Free (Fits)
variable {k R J ι κ μ ν : Type} [Field k] [OpField R] [Algebra k R] [Fintype J] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {S : Set Site} {r : ℕ}
  (F : FormsAsCovers.Hall.Angles.RankFn ((Axes.space r).Mod R)) (K : (Variety.space k (Fin (r + 1))).Rep R) (j : R →+* Far R S) (c : ℝ) (o : ℤ)

def ev (j : R →+* R) (v : (J →₀ ℕ) → R) : Pol R J →+ R :=
  (Finsupp.liftAddHom fun m => (AddMonoidHom.mulRight (v m)).comp j.toAddMonoidHom).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

omit [Fintype J] in
@[simp] theorem ev_single (j : R →+* R) (v : (J →₀ ℕ) → R) (m a) : ev j v (.single m a) = j a * v m := Finsupp.liftAddHom_apply_single ..

def onParts (α : ι → ℤ) (A : Matrix ι κ (Pol R (Fin (r + 1)))) : (∀ s, K.Part (α s)) →ₗ[R] κ → K where
  toFun v := vm K j A fun s => inPart K _ (v s)
  map_add' _ _ := map_add (vm K j A) ..
  map_smul' _ _ := by ext; simp only [vecMulAction_apply, Pi.smul_apply, map_smul, smul_sum, RingHom.id_apply]

structure Agrees : Prop where
  pos : 0 < c
  lives : Lives K S
  rank {ι κ : Type} [Fintype ι] [Fintype κ] {α : ι → ℤ} {β : κ → ℤ} {A : Matrix ι κ (Pol R (Fin (r + 1)))} : Graded α β A → (∀ s, o ≤ α s) → (∀ t, o ≤ β t) →
    F.r (mat α β A) = c * linearMapRealRank (onParts K j α A)

variable {F K j c o} {α : ι → ℤ} {β : κ → ℤ} {γ : μ → ℤ} {δ : ν → ℤ}

theorem graded_one [DecidableEq ι] : Graded α α (1 : Matrix ι ι (Pol R (Fin (r + 1)))) := fun s t => by
  rw [one_apply]; split; exacts [.single _ (by simp [*]), .zero]

namespace Agrees
variable [Tame K] (h : Agrees F K j c o)
include h

theorem dim (l : ∀ s, o ≤ α s) : F.dim (fr r R α) = c * rdim R (∀ s, K.Part (α s)) := by
  classical
  rw [← linearMapRealRank_of_injective (f := onParts K j α 1) fun x y e => funext fun s => Variety.Rep.Part.ext congr($((h.lives.one _).symm.trans (e.trans (h.lives.one _))) s),
    ← h.rank graded_one l l]
  refine congrArg F.r (fr_ext fun s t => ?_)
  obtain rfl | n := eq_or_ne s t
  exacts [by simp [act_one], by simp [n, biproduct.ι_π_ne]]

theorem cycles {A : Matrix ι κ _} {A' : Matrix μ ν _} {e : Matrix μ ι _} {f : Matrix ν κ (Pol R (Fin (r + 1)))} (gA : Graded α β A) (gA' : Graded γ δ A')
    (ge : Graded γ α e) (lα : ∀ s, o ≤ α s) (lβ : ∀ s, o ≤ β s) (lγ : ∀ s, o ≤ γ s) (lδ : ∀ s, o ≤ δ s)
    (le : F.dim (fr r R α) + F.r (mat γ δ A') ≤ F.r (biprod.lift (mat γ α e) (mat γ δ A')) + F.r (mat α β A)) (sq : A' * f = e * A) (u) (m : IsHomogeneousVector K α u) (z : vm K j A u = 0) :
    ∃ x, IsHomogeneousVector K γ x ∧ vm K j A' x = 0 ∧ vm K j e x = u := by
  classical
  have := (countableDualBasis_iff.1 (Tame.countableDualBasis K)).1
  have (ι : Type) [Fintype ι] : Module.Projective R (ι → K) := .of_equiv DFinsupp.linearEquivFunOnFintype
  let i : (∀ s, K.Part (α s)) →ₗ[R] ι → K := .pi fun s => inPart K _ ∘ₗ .proj s
  suffices (onParts K j γ A').ker.map (onParts K j γ e) = (onParts K j α A).ker.map i from
    let ⟨x, a, b⟩ := this.ge ⟨fun s => ⟨u s, m s⟩, z, rfl⟩; ⟨_, fun s => (x s).2, a, b⟩
  refine eq_of_le_of_realDim_le ?_ ?_
  · rintro _ ⟨x, z, rfl⟩
    exact ⟨fun s => ⟨_, h.lives.mem (j := j) ge (fun s => (x s).2) s⟩, (h.lives.mul e A _).trans (by rw [← sq, ← h.lives.mul]; exact (congrArg _ z).trans (map_zero _)), rfl⟩
  grw [rank_cols] at le
  rw [h.dim lα, h.rank gA lα lβ, h.rank gA' lγ lδ, h.rank (A := e.fromCols A') (β := Sum.elim α δ) (fun s => Sum.rec (ge s) (gA' s)) lγ (Sum.rec lα lδ), ← mul_add, ← mul_add,
    mul_le_mul_iff_right₀ h.pos] at le
  have a := realModuleDim_inf_ker_add_map (onParts K j γ e) (onParts K j γ A').ker
  rw [show (onParts K j γ A').ker ⊓ (onParts K j γ e).ker = (onParts K j γ (e.fromCols A')).ker from Submodule.ext fun x =>
    (and_comm.trans (and_congr funext_iff funext_iff)).trans ((funext_iff (f := onParts K j γ (e.fromCols A') x) (g := 0)).trans Sum.forall).symm] at a
  rw [← realModuleDim_congr (Submodule.equivMapOfInjective i (fun x y e => funext fun s => Variety.Rep.Part.ext congr($e s)) _)]
  linarith [realDim_ker_add_lrank (onParts K j α A), realDim_ker_add_lrank (onParts K j γ A'), realDim_ker_add_lrank (onParts K j γ (e.fromCols A'))]

theorem exact {A : Matrix ι κ _} {B : Matrix κ μ _} (gA : Graded α β A) (gB : Graded β γ B) (lα : ∀ s, o ≤ α s) (lβ : ∀ s, o ≤ β s) (lγ : ∀ s, o ≤ γ s)
    (e : F.r (mat α β A) + F.r (mat β γ B) = F.dim (fr r R β)) (sq : A * B = 0) (v) (m : IsHomogeneousVector K β v) (z : vm K j B v = 0) : ∃ u, IsHomogeneousVector K α u ∧ vm K j A u = v :=
  (h.cycles (A' := 0) (f := 0) (δ := α) gB (fun _ _ => .zero) gA lβ lγ lα lα (by
    simpa [← e, F.zero] using F.left (biprod.lift (mat α β A) (mat α α 0)) biprod.fst) (by simp [sq]) v m z).imp fun _ h => ⟨h.1, h.2.2⟩

end Agrees
end GaussianCohomology.Family.Smooth
