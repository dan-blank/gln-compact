import ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.RankBound
import ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.TwistedBlocks
noncomputable section
namespace ArtinSoluble.G.LayerInduction
open Matrix Charts Sum
variable {B Δ ι : Type} [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι] [CommGroup Δ] [Fintype Δ] [DecidableEq Δ]
  {p : ℕ} [Fact p.Prime] {D : R.Setting p} {C : Ctx D} {L L' : LimitField p} {v : ι → Place p} {c : ι → ι}

theorem good_of_mem (hL : IsFld D L) {u x : Place p} (h : D.Good u) : x ∈ u.prime L → D.Good x := by
  rintro ⟨g, hg, rfl⟩; rwa [D.good_smul (D.K_galois.le (hL.reached.le_K hg))]

theorem ample_up (Q : Gal D L L' Δ) (am : C.Ample L) (hv : Lines D L v c) (sp : ∀ i, (v i).Split D.K L')
    (en : enough (Fintype.card Δ * rk D L) ≤ Fintype.card {i // c i = i}) :
    ∃ c' χ, Lines D L' (Q.up v) c' ∧ C.Nice L' χ (Q.up v) ∧ Full c' (rk D L') (C.P L' C.red χ (Q.up v)).uncurry := by
  have fL := Q.step.lower
  obtain ⟨k, hk⟩ := even_rk fL.reached.le_K
  obtain ⟨y, ly, hy⟩ := exists_free Q.lay' ((Set.finite_range v).image _) (Fin k)
  obtain ⟨B, _, _, w, cB, j, W, X, ej, inj, hj, jW, gd, mn, -⟩ := exists_main Q am (hv.sum (ly L fL Q.step.galois.le) fun i => (hy i).2.1)
    (Sum.forall.2 ⟨sp, fun i => (hy i).2.2.1⟩) (en.trans (Fintype.card_le_of_injective _ (Subtype.map_injective (by simp) inl_injective)))
  let f : ι × Δ → B × Δ := Prod.map (j ∘ inl) id
  let g : (Fin k ⊕ Fin k) × Δ → B × Δ := Prod.map (j ∘ inr) id
  have hf : Function.Injective f := (inj.comp inl_injective).prodMap Function.injective_id
  have ic := X.cover.inv
  obtain ⟨cf, hcf⟩ : ∃ cf : _ → _, ∀ a, X.c (f a) = f (cf a) := ⟨fun a => (c a.1, (X.c (f a)).2), fun a => Prod.ext ((X.cover.comm _).trans (hj _)) rfl⟩
  obtain ⟨cg, hcg⟩ : ∃ cg : _ → _, ∀ a, X.c (g a) = g (cg a) := ⟨fun a => (a.1.swap, (X.c (g a)).2), fun a => Prod.ext ((X.cover.comm _).trans (hj _)) rfl⟩
  have good : ∀ i ∉ Set.range (inl ∘ f), D.Good (Sum.elim (Q.up w) X.z i) := by
    rintro (⟨q, d⟩ | z) h
    · refine good_of_mem (u := w q) fL ?_ ⟨_, (Q.γ d).2, rfl⟩
      obtain ⟨i | i, rfl⟩ | h := gd q
      exacts [(h ⟨(i, d), rfl⟩).elim, (congrArg D.Good (congrFun ej (inr i))).mpr (hy i).1, h]
    · exact (X.hz z).1
  obtain ⟨ψ, ps, an, gψ, -, s, -⟩ := X.nice'.toPasses.unfold True Q.step.upper X.lines' (f := inl ∘ f)
    (fun i h => ⟨mt (X.lines'.inert_iff i).2 (not_inert Q.step.upper.reached.le_K (.inr (good i h))), fun ⟨a, e⟩ =>
      h ⟨cf a, by rw [← X.lines'.invol Q.step.upper i, ← e]; simp [hcf]⟩⟩) (fun _ => X.nice'.anti) (Set.finite_empty.image _)
  have l := X.lw'.comp hf fun a => (hcf a).symm
  rw [show Q.up v = Sum.elim (Q.up w) X.z ∘ inl ∘ f from funext fun a => congrArg ((Q.γ a.2).1 • ·) (congrFun ej (inl a.1)).symm, Q.rk]
  refine ⟨cf, ψ, l, ⟨ps, gψ X.nice'.good good, an trivial⟩, fun H hH => ?_⟩
  have icf := l.invol Q.step.upper
  have low := X.indepκ.rank (inj.comp inr_injective) (by simp [hk])
  have sD := skew_diff X.situation_map_red.skew
  have al := mn.all
  have up := mn.rank (Sum.elim f g) (X.c ∘ Sum.elim f g) (by simp [f, g, jW]) (by simp [f, g, jW, X.cover.comm, hj])
  generalize diff (free fun e => (X.M e).map C.red) = M at *
  rw [show M.submatrix g g = (M.submatrix (Sum.elim f g) (X.c ∘ Sum.elim f g)).toBlocks₂₂.submatrix id cg from
    Matrix.ext fun a b => congrArg (M (g a)) (ic.eq_iff.1 (hcg b))] at low
  obtain ⟨U, hU⟩ := exists_gram_eq (two_ne C) (M := M.submatrix (Sum.elim f g) (X.c ∘ Sum.elim f g)) (fun a b => by simpa [ic _] using sD (Sum.elim f g a) (X.c (Sum.elim f g b))) up
    (low.trans (rank_submatrix_le _ _ _))
    (N := (diff H).submatrix id cf) (fun a b => by simpa [icf _] using skew_diff hH.skew a (cf b)) ((rank_submatrix_le _ _ _).trans hH.rank)
  obtain ⟨D', al, hD'⟩ := (isLim_limit _ _ _).gram ic al (g := g) hf (by rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩) <;> exact jW _) (fun a => ⟨_, (hcg a).symm⟩)
    (by simp [Prod.ext_iff, X.cover.comm, g, hj, inj.eq_iff]) (by simp [f, g, inj.eq_iff]) U
  obtain ⟨H, hH', rfl⟩ := extend_pair icf ic hf hcf hH
  rw [P_eq_principalMinor_map _ X.hM] at s
  have := limit_spec (H := H) (two_ne C) s id hf (by simp) ((isLim_limit _ _ _).congr (al _ (hH'.skew true)) (by
    rintro e _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    have := congrFun₂ (hD'.trans hU) a (cf b)
    simp only [submatrix_apply, Function.comp, hcf, icf _] at this
    cases e <;> simp [this, diff]))
  unfold part at this
  simp only [Finset.image_id] at this
  exact this

structure CoefficientDatum (p : ℕ) where
  L : LimitField p
  ι : Type
  [f : Fintype ι]
  [d : DecidableEq ι]
  w : ι → Place p
  e : Bool
  J : Finset ι

attribute [local instance] CoefficientDatum.f CoefficientDatum.d

theorem mem_primes {x : Place p} {K : Subgroup (𝔾 p)} : x ∈ primesOf K (Set.range v) ↔ ∃ i, x ∈ (v i).prime K := Set.exists_range_iff
theorem self_primes {K : Subgroup (𝔾 p)} (i) : v i ∈ primesOf K (Set.range v) := mem_primes.2 ⟨i, Place.mem_prime_self _ _⟩
theorem up_primes (Q : Gal D L L' Δ) (a) : Q.up v a ∈ primesOf L (Set.range v) := mem_primes.2 ⟨a.1, _, (Q.γ _).2, rfl⟩

theorem Mats.unfold {Q : Gal D L L' Δ} {w : B → Place p} {cB} (X : Mats C Q w cB) : ∃ ψ, C.IsTwist L ψ ∧ C.IsGood L ψ ∧ C.Anti L ψ ∧
    C.Dominates L (primesOf L (Set.range w)) ψ X.χ ∧ ∀ H, SkewPair cB (rk D L) H →
      Spec (Sum.elim (C.P L' C.inc ψ (Q.up w)).uncurry (C.P L C.inc ψ w).uncurry)
        (Sum.elim (polys (subst (free fun e => (X.g e).map C.inc) H (free fun e => (X.M e).map C.inc))) (polys H)) := by
  have fL := Q.step.lower
  have le : L' ≤ L := Q.step.galois.le
  have dj : ∀ x ∈ primesOf L (Set.range w), x ∉ primesOf L (Set.range X.z) := by
    simp only [mem_primes]; exact fun x ⟨i, h⟩ ⟨y, h'⟩ => inl_ne_inr (idx_eq (i := inl i) (j := inr y) X.lines.distinct h h')
  have gd : ∀ x ∈ primesOf L (Set.range X.z), D.Good x := fun x h => (mem_primes.1 h).elim fun y => good_of_mem fL (X.hz y).1
  obtain ⟨ψ, tw, un, an, gψ, -⟩ := Ctx.exists_unfolds True fL (X.lw.cSet fL) (X.lz.cSet fL) (Set.disjoint_left.2 dj)
    (fun x h => not_inert fL.reached.le_K (.inr (gd x h))) X.nice.twist X.nice.reg (by
      rintro _ (⟨_, ⟨i, rfl⟩, g, hg, rfl⟩ | ⟨_, ⟨i, rfl⟩, g, hg, rfl⟩) <;> refine Ctx.Through.smul ?_ fL.reached.le_K X.nice.reg.isChar' hg
      exacts [X.nice.through (inl i), X.nice.through (inr i)]) (fun _ => X.nice.anti) (Set.finite_empty.image _)
  refine ⟨ψ, tw, gψ X.nice.good gd, an trivial, un.dominates, fun H hH => ?_⟩
  refine (X.situation_map_inc.cl (by simp) hH).spec (fun y => Sum.elim (polys (subst _ (pairOfEntryList y) _)) (polys (pairOfEntryList y)))
    (Sum.forall.2 ⟨fun x => (reg_subst _ _ _ x.1).pminor x.2, fun x => HasRegularEntries.pminor (M := fun y => pairOfEntryList y x.1) (fun _ _ => reg_apply _) x.2⟩) ?_
  rintro y ⟨t, ht, h⟩
  choose g' g1 g2 using fun e => (h e).1
  choose G' G1 G2 using fun e => (h e).2
  have : ∀ x, ∃ s : C.Ω, (x ∉ primesOf L (Set.range X.z) → s = 0) ∧ ∀ y, x ∈ (X.z y).prime L → s = t y := fun x => by
    rw [mem_primes]
    by_cases h : ∃ y, x ∈ (X.z y).prime L
    exacts [h.elim fun y hy => ⟨t y, fun n => (n h).elim, fun _ h' => congrArg t (idx_eq X.lz.distinct hy h')⟩, ⟨0, fun _ => rfl, fun y hy => (h ⟨y, hy⟩).elim⟩]
  choose T T0 T1 using this
  have sT : Slopes D L True (primesOf L (Set.range X.z)) T := by
    refine ⟨T0, fun g hg x => ?_, fun _ x => ?_⟩ <;> by_cases h : x ∈ primesOf L (Set.range X.z)
    · obtain ⟨y, hy⟩ := mem_primes.1 h
      rw [T1 x y hy, T1 _ y (mem_iff.1 hy ▸ ⟨g, hg, rfl⟩)]
    · rw [T0 x h, T0 _ fun h' => h (by simpa using (X.lz.cSet fL).stable g⁻¹ (L.inv_mem hg) _ h')]
    · obtain ⟨y, hy⟩ := mem_primes.1 h
      rw [T1 x y hy, T1 _ _ (conj_idx X.lz fL hy), ht]
    · rw [T0 x h, T0 _ fun h' => h (by
        simpa [sq, mul_smul] using (X.lz.cSet fL).stable _ (L.inv_mem (fL.reached.N_le D.c_sq)) _ ((X.lz.cSet fL).cStable _ h')), neg_zero]
  have hub : ∀ x ∈ primesOf L (Set.range X.z), x.I ≤ L' ∧ ∃ y, x ∈ (X.z y).prime L' := by
    rintro _ ⟨_, ⟨y, rfl⟩, g, hg, rfl⟩
    refine ⟨fun x hx => by simpa [mul_assoc] using Q.step.galois.conj_mem g hg _ (X.lines'.unram (inr y) (Place.mem_I_smul.1 hx)), ?_⟩
    obtain ⟨x, hx, d, hd, -, rfl⟩ := Q.hub (X.hz y).2.2.2 hg
    exact ⟨y, x, hx, by simp [mul_smul, Place.mem_D.1 hd]⟩
  have e1 : (fun i => T (Sum.elim (Q.up w) X.z i) / deg L L' (Sum.elim (Q.up w) X.z i)) = Sum.elim (0 : B × Δ → C.Ω) fun z => t z / Fintype.card Δ := by
    ext (a | y); exacts [by simp [T0 _ (dj _ (up_primes Q a))], by simp [T1 _ y (Place.mem_prime_self _ _), X.hz, Q.card]]
  have e2 : (fun i => T (Sum.elim w X.z i) / deg L L (Sum.elim w X.z i)) = Sum.elim (0 : B → C.Ω) t := by
    ext (a | y); exacts [by simp [T0 _ (dj _ (self_primes a))], by simp [T1 _ y (Place.mem_prime_self _ _), deg, Subgroup.relIndex_eq_one.2 inf_le_right]]
  have G3 := fun e => (G1 e).poly
  have g3 := fun e => (g1 e).poly
  simp only [← e1, ← P_eq C.inc (X.hM _)] at G3
  simp only [← e2, ← P_eq C.inc (X.hg _)] at g3
  let I : Bool × Finset (B × Δ) ⊕ Bool × Finset B → CoefficientDatum p :=
    Sum.elim (fun x => ⟨L', _, Sum.elim (Q.up w) X.z, x.1, x.2.image inl⟩) fun x => ⟨L, _, Sum.elim w X.z, x.1, x.2.image inl⟩
  refine (congrArg₂ Spec (funext ?_) (funext ?_)).mp (un.spec T sT _ (fun s => (I s).L) (fun _ => 1) (fun s => (I s).e) (fun s => (I s).ι) (fun s => (I s).w) (fun s => (I s).J) ?_ ?_ ?_)
  all_goals try simp only [mul_one]
  all_goals rintro (⟨e, J⟩ | ⟨e, J⟩)
  · exact (congrFun (Ctx.P_comp (w := Sum.elim (Q.up w) X.z) C.inc inl e) J).symm
  · exact (congrFun (Ctx.P_comp (w := Sum.elim w X.z) C.inc inl e) J).symm
  · exact (congrFun (G3 e).2 _).trans ((congrFun (part_pminor_eq_pminor_submatrix inl_injective _) J).trans (congrArg (pminor · J) (G2 e)))
  · exact (congrFun (g3 e).2 _).trans ((congrFun (part_pminor_eq_pminor_submatrix inl_injective _) J).trans (congrArg (pminor · J) (g2 e)))
  · exact ⟨le, Ctx.isFin_one Q.step.upper.reached.le_K, by rw [mul_one]; exact X.isArtinSituation.reg, fun x h => ⟨(hub x h).1, fun _ _ _ => rfl⟩, X.lines'.distinct,
      Sum.forall.2 ⟨fun a => .inl (up_primes Q a), fun y => .inr (self_primes y)⟩, by rw [mul_one]; exact X.isArtinSituation.through, fun x h _ => (hub x h).2.elim fun y h => ⟨inr y, h⟩⟩
  · exact ⟨le_rfl, Ctx.isFin_one fL.reached.le_K, by rw [mul_one]; exact X.nice.reg, fun x h => ⟨(hub x h).1.trans le, fun _ _ _ => rfl⟩, X.lines.distinct,
      Sum.forall.2 ⟨fun a => .inl (self_primes a), fun y => .inr (self_primes y)⟩, by rw [mul_one]; exact X.nice.through, fun x h _ => (mem_primes.1 h).elim fun y h => ⟨inr y, h⟩⟩
  · exact Finset.forall_mem_image.2 fun a _ => up_primes Q a
  · exact Finset.forall_mem_image.2 fun a _ => self_primes a
  · exact (G3 e).1
  · exact (g3 e).1

end ArtinSoluble.G.LayerInduction
