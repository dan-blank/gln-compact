import GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Eigenvalues.Defs
import GaussianModel.RankTwo.Foundations.ValuedLimits.Ultrapower

noncomputable section
namespace SteinbergRankThree.Gauss.MatrixValuedPoint
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Equiv

variable {F E : Lin} [Tensor F] [Tensor E] {k : SubField F} {e : Maass.PPoint k E} {R S : Set Site} {ι κ : Type} [Finite ι] [Finite κ]
  {X : F.Sub ι} {g : Perm Site} (x : MatrixValuedPoint e R)

theorem on_of_subset (c : S.Countable) (l : R ⊆ S) (o : On Rᶜ X) (s : On S X) : On S (x X) :=
  (on_iff c).2 fun g f => by rw [← x.map_perm o fun _ m => f _ (l m), On.fixed s f]

variable (c : R.Countable)
include c

variable {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] {t : ∀ i, Tests (K i)} (V : ValuedLimit 𝒰 K t)
  {e : ∀ i, Maass.PPoint k (K i)} (x : ∀ i, MatrixValuedPoint (e i) R)

theorem hasLim (o : On Rᶜ X) : HasLim fun i => x i X :=
  let ⟨_, s, p⟩ := exists_on X
  .of_on (c.union s) fun i => (x i).on_of_subset (c.union s) Set.subset_union_left o (On.inr p)

@[simps] def lim (e' : Maass.PPoint k V.K) (h : ∀ {ι : Type} [Finite ι] (X : F.Sub ι), e' X = V.lim fun i => e i X) : MatrixValuedPoint e' R where
  toFun X := V.lim fun i => x i X
  le_comap a b l := have := hasLim c x a; have := hasLim c x b; V.lim_le_comap (.of_forall fun i => (x i).le_comap a b l)
  map_perm o f := by have := hasLim c x o; simp only [(x _).map_perm o f, V.lim_perm]
  const {_ _ X} o m := by
    have := hasLim c x o
    have : HasLim fun i => e i X := .of_imp (fun _ => X) fun i _ => (e i).on m
    exact (h X).le.trans (V.lim_le_lim fun i => (x i).const o m)

end SteinbergRankThree.Gauss.MatrixValuedPoint
