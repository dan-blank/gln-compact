import GaussianModel.SteinbergRankThree.Descent.Walls.FiltrationProducts
import GaussianModel.MaassForms.Variety.Axiomatic.Sheaves.ClassRelations

namespace SteinbergRankThree.Descent.Walls
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Surf Real

namespace Transport

section
variable {Ω : Lin} [Tensor Ω] {f g : Ω.Map Unit Unit} {N M Q : Ω.Sub Unit} {R : Set Site}

theorem image_inf (i : Indep f.graph M) (n : Indep N M) : f.image (N ⊓ M) = f.image N ⊓ M :=
  (le_inf (f.image_mono inf_le_left) ((f.image_mono inf_le_right).trans (Varieties.Printed.Sheaves.image_le_self i))).antisymm
    (Varieties.Printed.Sheaves.image_inf i n)

theorem image_mul (a : On R f.graph) (b : On Rᶜ g.graph) (n : On R N) (m : On Rᶜ M) : (f.comp g).image (N ⊓ M) = f.image N ⊓ g.image M := by
  rw [Lin.Map.image_comp, inf_comm N, image_inf (f := g) (by sites) (by sites), inf_comm, image_inf (by sites) (by sites)]

theorem exists_perm (σ) (f : Ω.Map Unit Unit) : ∃ g : Ω.Map Unit Unit, g.graph = perm σ f.graph ∧ ∀ N, g.image (perm σ N) = perm σ (f.image N) :=
  ⟨.ofGraph (perm σ f.graph) (by rw [← Hom.map_map]; simp) (by rw [← Hom.map_comap]; simp), by simp, by simp [Lin.Map.image]⟩

theorem rk_image (d : Disjoint Q f.ker) (l : N ≤ Q) : rk (f.image N) = rk N := by rw [Lin.Map.rk_image, excess_eq_rank_sub_rank_inf₂, (d.mono_left l).eq_bot]; simp

end

variable {K F : RankTwoForms.Ground} {e : K.Hom F} {A B : (Fun K.k).Sub Unit} {l : Multiset (Piece K)} {R T : Set Site} {J J' Q N Y Y' : (Fun F.k).Sub Unit}
  {g : (Fun F.k).Map Unit Unit} {t m m' m₂ m₂' : ℝ}

theorem lie_mono (h : Lie R l) (s : R ⊆ T) : Lie T l := fun p m => ⟨On.mono (h p m).1 s, On.mono (h p m).2 s⟩

theorem exists_lie (l : Multiset (Piece K)) : ∃ R : Set Site, R.Countable ∧ Lie R l := by
  have : Finite {p // p ∈ l} := l.finite_toSet
  obtain ⟨R, c, a⟩ := exists_on_family fun p : {p // p ∈ l} => p.1.lower
  obtain ⟨T, d, b⟩ := exists_on_family fun p : {p // p ∈ l} => p.1.upper
  exact ⟨_, c.union d, fun p m => ⟨On.inl (a ⟨p, m⟩), On.inr (b ⟨p, m⟩)⟩⟩

theorem filters_perm (h : Filters A B l) (σ : Equiv.Perm Site) : ∃ m, Filters (perm σ A) (perm σ B) m ∧ (∀ R, Lie R l → Lie (σ '' R) m) ∧
    ∀ Y f, total e (perm σ Y) m f = total e Y l f := by
  induction h with
  | single p =>
    refine ⟨_, .single ⟨perm σ p.lower, perm σ p.upper, p.slope, by simpa using p.lower_mem, by simpa using p.upper_mem, (perm σ).mono p.le, fun Y y a b => ?_⟩,
      by simp, fun Y f => ?_⟩
    · simpa [← poles_eq_chern] using p.bound (Y := perm σ⁻¹ Y) (by simpa) (by simpa using (perm σ⁻¹).mono a) (by simpa using (perm σ⁻¹).mono b)
    · have r (A : (Fun K.k).Sub Unit) : rk (perm σ Y ⊓ Fun.map e.emb (perm σ A)) = rk (Y ⊓ Fun.map e.emb A) :=
        Eq.trans (by simp) ((perm σ).rk_eq (Y ⊓ Fun.map e.emb A))
      simp only [total_single, Piece.part, r]
  | add _ _ a b =>
    obtain ⟨_, f, o, a⟩ := a; obtain ⟨_, g, o', b⟩ := b
    exact ⟨_, f.add g, fun R r => lie_add.2 ((lie_add.1 r).imp (o R) (o' R)), by simp [a, b]⟩

variable (e t J m m₂) in
structure Edge where
  Q : (Fun F.k).Sub Unit
  g : (Fun F.k).Map Unit Unit
  l : Multiset (Piece K)
  const : F.S.V.const Q
  pos : 0 < rk Q
  apart : Indep J Q
  graph : F.S.V.const g.graph
  inj : Disjoint Q g.ker
  filters : Filters ⊥ ⊤ l
  first : total e (g.image (J ⊓ Q)) l (fun x => exp (t * x)) ≤ m * rk Q
  second : total e (g.image Q) l (fun x => exp (2 * t * x)) ≤ m₂ * rk Q

theorem disjoint_of_rk (h : rk (g.image Q) = rk Q) : Disjoint Q g.ker := by
  rw [Lin.Map.rk_image, excess_eq_rank_sub_rank_inf₂, sub_eq_self] at h; exact disjoint_iff.2 (by simpa using h)

theorem Edge.perm (d : Edge e J t m m₂) {σ : Equiv.Perm Site} (h : perm σ J = J') : ∃ c : Edge e J' t m m₂,
    c.Q = GaussianFoundations.perm σ d.Q ∧ c.g.graph = GaussianFoundations.perm σ d.g.graph ∧ ∀ R, Lie R d.l → Lie (σ '' R) c.l := by
  subst h
  obtain ⟨g, a, b⟩ := exists_perm σ d.g
  obtain ⟨l, f, o, s⟩ := filters_perm (e := e) d.filters σ
  exact ⟨⟨_, g, l, by simpa using d.const, by simpa only [Emb.rk_eq] using d.pos, d.apart.perm σ, a ▸ F.S.V.const.perm_mem _ d.graph,
    disjoint_of_rk (by rw [b, Emb.rk_eq, Emb.rk_eq, rk_image d.inj le_rfl]), by simpa using f, by rw [← Hom.map_inf, b, s, Emb.rk_eq]; exact d.first,
    by rw [b, s, Emb.rk_eq]; exact d.second⟩, rfl, a, o⟩

theorem Edge.off (d : Edge e J t m m₂) (r : R.Countable) (s : T.Countable) (o : On Rᶜ J) :
    ∃ c : Edge e J t m m₂, On (R ∪ T)ᶜ c.Q ∧ On Rᶜ c.g.graph ∧ Lie Rᶜ c.l := by
  obtain ⟨S, U, cs, cu, dis, j, q⟩ := d.apart.exists_countable
  obtain ⟨V, cv, g⟩ := exists_on d.g.graph
  obtain ⟨W, cw, l⟩ := exists_lie d.l
  obtain ⟨σ, fix, new⟩ := exists_copy (cs.mono (Set.sdiff_subset (t := R))) (((cu.union cv).union cw).mono Set.sdiff_subset) (r.union s) Set.disjoint_sdiff_right
  obtain ⟨c, a, b, o'⟩ := d.perm (On.fixed (On.inter j o) fix)
  replace new x m := Set.disjoint_right.1 new (Set.mem_image_of_mem σ (x := x) m)
  have all {X} (h : X ⊆ U ∪ V ∪ W) : σ '' X ⊆ Rᶜ := Set.image_subset_iff.2 fun x m r => new x ⟨h m, fun s => s.2 (fix x s ▸ r)⟩ (.inl r)
  exact ⟨c, a ▸ On.mono (On.image q σ) (Set.image_subset_iff.2 fun x m => new x ⟨.inl (.inl m), fun s => Set.disjoint_left.1 dis s.1 m⟩),
    b ▸ On.mono (On.image g σ) (all (by grind)), lie_mono (o' W l) (all Set.subset_union_right)⟩

theorem total_exp {m : Multiset (Piece K)} (t : ℝ) : (total e Y l fun x => total e Y' m fun y => exp (t * (x + y))) =
    (total e Y l fun x => exp (t * x)) * total e Y' m fun x => exp (t * x) := by
  simp only [mul_add, exp_add, total_mul]
  rw [mul_comm, ← total_mul]; simp only [mul_comm]

theorem Edge.mul (d : Edge e J t m m₂) (d' : Edge e J' t m' m₂') (i : Indep J J') : Nonempty (Edge e (J ⊓ J') t (m * m') (m₂ * m₂')) := by
  obtain ⟨S, T, cs, ct, dis, j, j'⟩ := i.exists_countable
  obtain ⟨a, q, g, l⟩ := d.off ct ct (by sites)
  obtain ⟨U, cu, u⟩ := exists_on a.Q
  obtain ⟨V, cv, v⟩ := exists_on a.g.graph
  obtain ⟨W, cw, w⟩ := exists_lie a.l
  obtain ⟨R, r, j, j', q, g, l⟩ : ∃ R : Set Site, R.Countable ∧ On R J ∧ On Rᶜ J' ∧ On R a.Q ∧ On R a.g.graph ∧ Lie R a.l :=
    ⟨(S ∪ U ∪ V ∪ W) \ T, (((cs.union cu).union cv).union cw).mono Set.sdiff_subset, by sites, by sites, by sites, by sites,
      fun p m => ⟨On.inter (On.inr (w p m).1) (l p m).1, On.inter (On.inr (w p m).2) (l p m).2⟩⟩
  obtain ⟨b, q', g', l'⟩ := d'.off r r j'
  obtain ⟨n, f, -, -, s⟩ := a.filters.mul b.filters l l'
  have rq : rk (a.Q ⊓ b.Q) = _ := Indep.rk_inf (by sites)
  have prod {Y Y' t m m'} (y : On R Y) (y' : On Rᶜ Y') (h : total e (a.g.image Y) a.l (fun x => exp (t * x)) ≤ m * rk a.Q)
      (h' : total e (b.g.image Y') b.l (fun x => exp (t * x)) ≤ m' * rk b.Q) :
      total e ((a.g.comp b.g).image (Y ⊓ Y')) n (fun x => exp (t * x)) ≤ m * m' * rk (a.Q ⊓ b.Q) := by
    rw [image_mul g g' y y', s e _ (by sites) (by sites), total_exp, rq, mul_mul_mul_comm]
    exact mul_le_mul h h' (total_nonneg fun _ => exp_nonneg _) ((total_nonneg fun _ => exp_nonneg _).trans h)
  refine ⟨a.Q ⊓ b.Q, a.g.comp b.g, n, Class.inf _ a.const b.const, rq ▸ mul_pos a.pos b.pos, by sites [a.apart, b.apart], ?_, disjoint_of_rk ?_, by simpa using f,
    inf_inf_inf_comm J a.Q .. ▸ prod (by sites) (by sites) a.first b.first, prod q (by sites) a.second b.second⟩
  · rw [Lin.Map.graph_comp]; exact Class.relComp _ a.graph b.graph
  · rw [image_mul g g' q (by sites), Indep.rk_inf (by sites), rq, rk_image a.inj le_rfl, rk_image b.inj le_rfl]

end Transport

variable {K F : RankTwoForms.Ground} {e : K.Hom F}

end SteinbergRankThree.Descent.Walls
