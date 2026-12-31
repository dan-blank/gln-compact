import ArtinConjecture.AllFields.GammaSpaces.LadderLimits.HomotopyUltraproduct
import ArtinConjecture.AllFields.GammaSpaces.LadderLimits.BorelCriterion
import ArtinConjecture.AllFields.GammaSpaces.FiniteProjectiveDimension.Criteria
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Lim
attribute [local irreducible] stableSimplicialChains ConeFiniteProjDim
variable {p : ℕ} [Fact p.Prime] {C : Type} [Group C] (hC : Nat.card C = p)

def TopDeg {R : Type} [CommRing R] (d : ℕ) (K : ChainComplex (ModuleCat.{0} R) ℕ) : Prop := ∀ i, d < i → IsZero (K.homology i)

include hC

section
variable {k : Type} [Field k] [CharP k p]

variable (k) in
lemma exists_crit (d : ℕ) : ∃ g : SingleObj.star C ⟶ .star C, ∀ {P Q : SingleObj C ⥤ ChainComplex (ModuleCat.{0} k) ℕ} (f : P ⟶ Q),
    TopDeg d (P.obj (.star _)) → TopDeg d (Q.obj (.star _)) →
      (ConeFiniteProjDim f ↔ FiniteProjectiveDimension₂.BorelHomologyInjective p (P.map g) (Q.map g) d (f.app _) ∧ FiniteProjectiveDimension₂.BorelHomologySurjective p (P.map g) (Q.map g) (d + 1) (f.app _)) := by
  have := isCyclic_of_prime_card hC
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  exact ⟨g, fun f a b => finPd_iff_borel g ((orderOf_eq_card_of_forall_mem_zpowers hg).trans hC) hg f fun i hi =>
    (quasiIsoAt_iff_isIso_homologyMap _ _).2 ((a i hi).isIso (b i hi) _)⟩

lemma finPd_colim {𝓘 : Type*} [Category* 𝓘] [HasColimitsOfShape ℕ 𝓘] (T : 𝓘 ⥤ ChainComplex (ModuleCat.{0} k) ℕ) [PreservesColimitsOfShape ℕ T]
    {X Y : SingleObj C ⥤ ℕ ⥤ 𝓘} (f : X ⟶ Y) (d : ℕ) (hX : ∀ c, TopDeg d (T.obj ((X.obj (.star _)).obj c))) (hY : ∀ c, TopDeg d (T.obj ((Y.obj (.star _)).obj c)))
    (h : ∀ c, ConeFiniteProjDim ((each _ T).map (Functor.whiskerRight f ((evaluation _ _).obj c)))) : ConeFiniteProjDim ((each _ T).map (Functor.whiskerRight f colim)) := by
  obtain ⟨g, crit⟩ := exists_crit hC k d
  have l (F : ℕ ⥤ 𝓘) := isColimitOfPreserves T (colimit.isColimit F)
  have t (F : ℕ ⥤ 𝓘) (h : ∀ c, TopDeg d (T.obj (F.obj c))) : TopDeg d (T.obj (colimit F)) := fun i hi => (IsZero.iff_id_eq_zero _).2 <|
    (isColimitOfPreserves (HomologicalComplex.homologyFunctor _ _ i) (l F)).hom_ext fun c => (h c i hi).eq_of_src _ _
  have w {F G : ℕ ⥤ 𝓘} (u : F ⟶ G) (c) := ((CommSq.mk (ι_colimMap u c).symm).map T).w
  exact (crit _ (t _ hX) (t _ hY)).2 <| borel_colim (isCol (l (X.obj (.star _)))) (isCol (l (Y.obj (.star _)))) (Functor.whiskerRight (X.map g) T)
    (Functor.whiskerRight (Y.map g) T) (Functor.whiskerRight (f.app _) T) (w _) (w _) (w _) fun c => (crit _ (hX c) (hY c)).1 (h c)

end

theorem IsTateEquivalence.colim {X Y : SingleObj C ⥤ ℕ ⥤ GSp} (f : X ⟶ Y) (d : ℕ)
    (hX : ∀ i, d < i → ∀ c, IsZero ((H (ZMod p) i).obj ((X.obj (.star _)).obj c)))
    (hY : ∀ i, d < i → ∀ c, IsZero ((H (ZMod p) i).obj ((Y.obj (.star _)).obj c)))
    (h : ∀ c, IsTateEquivalence p (Functor.whiskerRight f ((evaluation _ _).obj c))) : IsTateEquivalence p (Functor.whiskerRight f colim) :=
  finPd_colim hC (ch (ZMod p)) f d (fun c i hi => hX i hi c) (fun c i hi => hY i hi c) h

end ArtinAllFields.GammaSpaceModel.Lim
