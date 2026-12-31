import ArtinConjecture.AllFields.GammaSpaces.Foundations.Operations
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

variable (p : ℕ) [Fact p.Prime] (κ : Type) [CommRing κ]

structure WittSphere where
  X : SingleObj κˣ ⥤ GSp
  flat : GSp.Flat (X.obj (SingleObj.star _))
  w : ∀ n, ((X.obj (SingleObj.star _)).obj n).obj .one → WittVector p κ
  w_map : ∀ {m n} (θ : m ⟶ n) x, w n (((X.obj (SingleObj.star _)).map θ).app .one x) = w m x
  w_add : ∀ n (x : ((X.obj (SingleObj.star _)).obj n).obj (.of Bool)),
    w n (((X.obj (SingleObj.star _)).obj n).map (FinPt.ind .univ) x) =
      w n (((X.obj (SingleObj.star _)).obj n).map (FinPt.ind (K := .of Bool) {true}) x) +
      w n (((X.obj (SingleObj.star _)).obj n).map (FinPt.ind (K := .of Bool) {false}) x)
  w_act : ∀ (g : κˣ) n x, w n (((X.map (X := SingleObj.star _) (Y := SingleObj.star _) g).app n).app .one x) =
    WittVector.teichmuller p (g : κ) * w n x
  quasiIso : ∀ (a : ℕ) (V : ModuleCat.{0} (ZMod (p ^ a))) (q : WittVector p κ →+ V), Function.Surjective q →
    (∀ x, q x = 0 ↔ (p : WittVector p κ) ^ a ∣ x) →
    ∃ ε : (underivedChains (ZMod (p ^ a))).obj (X.obj (SingleObj.star _)) ⟶ (Functor.const _).obj V,
      QuasiIso ((alternatingFaceMapComplex _).map ε) ∧ ∀ n x, ε.app n (linMk _ x) = q (w n x)

end ArtinAllFields.GammaSpaceModel
