import AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part02
import AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part05

namespace PadicSections.GrothendieckTeichmullerTheory.T
open Set
variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]

theorem zpow_mem_discretePathClasses (hU : UBas) {x : X} {g : PathGroupoidUniversalGroup X} (hg : g ∈ DiscretePathClasses x x) (m : ℤ) : g ^ m ∈ DiscretePathClasses x x := by
  rw [← (hU X).1 x] at hg ⊢
  exact (DiscreteFundamentalGroup x).zpow_mem hg m

theorem discretePathMap_map_of_eq (g : C(Y, W)) (f : C(X, Y)) (h : C(X, W)) (e : ∀ x, g (f x) = h x) {x y : X}
    {u : PathGroupoidUniversalGroup X} (hu : u ∈ DiscretePathClasses x y) : umap g (umap f u) = umap h u := by
  obtain ⟨p, rfl⟩ := hu
  rw [discretePathMap_discretePathClass₂, discretePathMap_discretePathClass₂, discretePathMap_discretePathClass₂]
  exact discretePathClass_congr₃ _ _ fun s => e _

theorem discretePathMap_id_of_mem {x y : X} {u : PathGroupoidUniversalGroup X} (hu : u ∈ DiscretePathClasses x y) : umap (ContinuousMap.id X) u = u := by
  obtain ⟨p, rfl⟩ := hu
  rw [discretePathMap_discretePathClass₂]; rfl

theorem bijOn_pathMap_of_homeomorph (F : C(X, Y)) (hF : IsHomeomorph F) (a b : X) :
    BijOn (umap F) (DiscretePathClasses a b) (DiscretePathClasses (F a) (F b)) ∧ BijOn (profinitePathMap F) (P a b) (P (F a) (F b)) := by
  obtain ⟨-, g, h1, h2, hg⟩ := isHomeomorph_iff_exists_inverse.1 hF
  let E : C(Y, X) := ⟨g, hg⟩
  have e1 : ∀ x, E (F x) = x := h1
  have e2 : ∀ y, F (E y) = y := h2
  constructor
  · refine InvOn.bijOn (f' := umap E) ⟨fun u hu => ?_, fun u hu => ?_⟩
      (fun u hu => umap_mem_ud F hu) (fun u hu => ?_)
    · rw [discretePathMap_map_of_eq E F (.id _) e1 hu, discretePathMap_id_of_mem hu]
    · rw [discretePathMap_map_of_eq F E (.id _) e2 hu, discretePathMap_id_of_mem hu]
    · have := umap_mem_ud E hu
      rwa [e1, e1] at this
  · refine InvOn.bijOn (f' := profinitePathMap E) ⟨fun u _ => ?_, fun u _ => ?_⟩
      (fun u hu => P.map F hu) (fun u hu => ?_)
    · rw [← profinitePathMap_comp, show E.comp F = .id _ from ContinuousMap.ext e1, gmap_id_apply]
    · rw [← profinitePathMap_comp, show F.comp E = .id _ from ContinuousMap.ext e2, gmap_id_apply]
    · have := P.map E hu
      rwa [e1, e1] at this

theorem bijOn_pathMap_prod (productStatement₂ : ProductStatement) (f : C(X, Y)) (k : C(X, W))
    (hF : IsHomeomorph fun x => (f x, k x)) (a b : X) :
    BijOn (fun g => (umap f g, umap k g)) (DiscretePathClasses a b) (DiscretePathClasses (f a) (f b) ×ˢ DiscretePathClasses (k a) (k b)) ∧
    BijOn (fun g => (profinitePathMap f g, profinitePathMap k g)) (P a b) (P (f a) (f b) ×ˢ P (k a) (k b)) := by
  have h1 := bijOn_pathMap_of_homeomorph (f.prodMk k) hF a b
  have h2 := productStatement₂ Y W (f.prodMk k a) (f.prodMk k b)
  constructor
  · refine (h2.1.comp h1.1).congr fun u hu => ?_
    exact Prod.ext (discretePathMap_map_of_eq _ _ f (fun _ => rfl) hu) (discretePathMap_map_of_eq _ _ k (fun _ => rfl) hu)
  · refine (h2.2.comp h1.2).congr fun u _ => ?_
    exact Prod.ext (profinitePathMap_comp _ _ u).symm (profinitePathMap_comp _ _ u).symm

theorem continuous_zp_pathGroup (g : G X) : Continuous (zp g) := (Hat.lift (zpowersHom _ g)).continuous

theorem zp_hat_of_eq_zpow₂ (g : G X) (m : Multiplicative ℤ) : zp g (Hat.of m) = g ^ m.toAdd :=
  Hat.lift_of _ _

theorem map_zp_pathGroup (f : G X →ₜ* G Y) (g : G X) (m : ProfiniteInt₃) : f (zp g m) = zp (f g) m :=
  congrFun (Hat.ext (f := fun m => f (zp g m)) (f.continuous.comp (continuous_zp_pathGroup g)) (continuous_zp_pathGroup (f g))
    fun m => by rw [zp_hat_of_eq_zpow₂, zp_hat_of_eq_zpow₂, map_zpow]) m

theorem one_zp_pathGroup (m : ProfiniteInt₃) : zp (1 : G X) m = 1 :=
  congrFun (Hat.ext (g := fun _ => (1 : G X)) (continuous_zp_pathGroup 1) continuous_const
    fun m => by rw [zp_hat_of_eq_zpow₂, one_zpow]) m

theorem zp_mem_loops {a : X} {g : G X} (hg : g ∈ P a a) (m : ProfiniteInt₃) : zp g m ∈ P a a := by
  refine (Hat.dense (G := Multiplicative ℤ)).induction_on m
    ((P.closed a a).preimage (continuous_zp_pathGroup g)) fun n => ?_
  rw [zp_hat_of_eq_zpow₂]
  exact mem_Pi.1 ((ProfiniteFundamentalGroup a).zpow_mem (mem_Pi.2 hg) _)

theorem surjOn_pathMap_of_bijOn_prod (productStatement₂ : ProductStatement) (f : C(X, Y)) (k : C(X, W))
    (hF : IsHomeomorph fun x => (f x, k x)) (a b : X) (q : Path (k a) (k b)) :
    SurjOn (umap f) (DiscretePathClasses a b) (DiscretePathClasses (f a) (f b)) ∧ SurjOn (profinitePathMap f) (P a b) (P (f a) (f b)) := by
  have h := bijOn_pathMap_prod productStatement₂ f k hF a b
  constructor
  · intro u hu
    obtain ⟨g, hg, e⟩ := h.1.surjOn (mk_mem_prod hu ⟨q, rfl⟩)
    exact ⟨g, hg, congrArg Prod.fst e⟩
  · intro u hu
    obtain ⟨g, hg, e⟩ := h.2.surjOn (mk_mem_prod hu (cls_mem q))
    exact ⟨g, hg, congrArg Prod.fst e⟩

theorem LMkK_ker (productStatement₂ : ProductStatement) (hU : UBas) (f : C(X, Y)) (k : C(X, W))
    (hF : IsHomeomorph fun x => (f x, k x)) (a b : X) (γ : Path a a) (δ : Path b b)
    (hγ : ∀ s, f (γ s) = f a)
    (hc : ∀ u ∈ DiscretePathClasses (k a) (k a), ∃ m : ℤ, u = umap k (discretePathClass γ) ^ m) :
    {g ∈ DiscretePathClasses a a | umap f g = 1} = Subgroup.zpowers (discretePathClass γ) ∧
    {g ∈ P a a | profinitePathMap f g = 1} = range (zp (cls γ)) ∧
    ((∀ s, f (δ s) = f b) → (∃ t ∈ DiscretePathClasses a b, t * discretePathClass γ = discretePathClass δ * t) →
      ∀ t ∈ DiscretePathClasses a b, t * discretePathClass γ = discretePathClass δ * t) := by
  have h := bijOn_pathMap_prod productStatement₂ f k hF a a
  have u1 : umap f (discretePathClass γ) = 1 := by
    rw [discretePathMap_discretePathClass₂, discretePathClass_congr₃ _ (Path.refl (f a)) hγ, discretePathClass_refl₄]
  have g1 : profinitePathMap f (cls γ) = 1 := by
    rw [gmap_cls_eq_cls_map, cls_congr _ (Path.refl (f a)) hγ, cls_refl]
  have hm : discretePathClass γ ∈ DiscretePathClasses a a := ⟨γ, rfl⟩
  refine ⟨Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_, ?_⟩
  · rintro g ⟨hg, e⟩
    obtain ⟨m, hm'⟩ := hc _ (umap_mem_ud k hg)
    refine ⟨m, h.1.injOn (zpow_mem_discretePathClasses hU hm m) hg ?_⟩
    simp only [map_zpow, u1, one_zpow, e, hm']
  · rintro _ ⟨m, rfl⟩
    exact ⟨zpow_mem_discretePathClasses hU hm m, by simp only [map_zpow, u1, one_zpow]⟩
  · rintro g ⟨hg, e⟩
    have : P (k a) (k a) ⊆ range (zp (profinitePathMap k (cls γ))) :=
      P.ind (isCompact_range (continuous_zp_pathGroup _)).isClosed fun p => by
        obtain ⟨m, hm'⟩ := hc _ ⟨p, rfl⟩
        refine ⟨Hat.of (Multiplicative.ofAdd m), ?_⟩
        rw [zp_hat_of_eq_zpow₂, gmap_cls_eq_cls_map, cls, cls, hm', map_zpow, discretePathMap_discretePathClass₂]; rfl
    obtain ⟨m, hm'⟩ := this (P.map k hg)
    refine ⟨m, h.2.injOn (zp_mem_loops (cls_mem γ) m) hg ?_⟩
    simp only [map_zp_pathGroup, g1, one_zp_pathGroup, e, hm']
  · rintro _ ⟨m, rfl⟩
    exact ⟨zp_mem_loops (cls_mem γ) m, by rw [map_zp_pathGroup, g1, one_zp_pathGroup]⟩
  · rintro hδ ⟨t0, ht0, e⟩ t ht
    have u2 : umap f (discretePathClass δ) = 1 := by
      rw [discretePathMap_discretePathClass₂, discretePathClass_congr₃ _ (Path.refl (f b)) hδ, discretePathClass_refl₄]
    refine (bijOn_pathMap_prod productStatement₂ f k hF a b).1.injOn (mul_mem_discretePathClasses₃ ht hm) (mul_mem_discretePathClasses₃ ⟨δ, rfl⟩ ht) ?_
    obtain ⟨m, hm'⟩ := hc _ (mul_mem_discretePathClasses₃ (inv_mem_discretePathClasses₃ (umap_mem_ud k ht0)) (umap_mem_ud k ht))
    rw [inv_mul_eq_iff_eq_mul] at hm'
    have e' := congrArg (umap k) e
    simp only [map_mul] at e'
    simp only [map_mul, u1, u2, mul_one, one_mul, Prod.mk.injEq, true_and]
    rw [hm', ← mul_assoc, ← e']; group

end PadicSections.GrothendieckTeichmullerTheory.T
