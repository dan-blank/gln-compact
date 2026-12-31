import GaussianModel.FormsAsCovers.Sheaf.Fibre.Generators

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Sheaf.Fibre

open CategoryTheory Limits RamanujanBound Filter Topology
open NullSerreQuotient (Q)

variable {I S : Type*} (𝒰 : Ultrafilter I) {K K' C : I → Type*} [∀ i, Category (K i)] [∀ i, Abelian (K i)] [∀ i, SemiLength (K i)] [∀ i, Category (K' i)]
  [∀ i, Abelian (K' i)] [∀ i, SemiLength (K' i)] [∀ i, Category (C i)] [∀ i, Abelian (C i)] [∀ i, SemiLength (C i)] (J : ∀ i, K i ⥤ C i) [∀ i, Scales (J i) 1]

abbrev famMap : BddFamily 𝒰 K ⥤ BddFamily 𝒰 C :=
  BddFamily.lift 𝒰 (fun i => BddFamily.eval 𝒰 K i ⋙ J i) fun X => X.2.imp fun _ h => h.mono fun i => ((len_obj (J i) _).trans (one_mul _)).trans_le

instance [∀ i, (J i).Additive] : (famMap 𝒰 J).Additive := ⟨BddFamily.hom_ext fun i => (J i).map_add⟩

variable {J} {E : ∀ i, K' i ⥤ C i} [∀ i, Scales (E i) 1] {act : ∀ i, S → (E i ⟶ E i)} {y : S} (is : ∀ i A, Gen (J i) ((E i).obj A) → Prop) {ε : I → ℝ}

abbrev famNat (f : ∀ i, E i ⟶ E i) : famMap 𝒰 E ⟶ famMap 𝒰 E :=
  ⟨fun X => BddFamily.homMk fun i => (f i).app (X.obj i), fun _ _ g => BddFamily.hom_ext fun i => (f i).naturality (g.hom i)⟩

def Termwise (A) (a : Gen (famMap 𝒰 J) ((famMap 𝒰 E).obj A)) : Prop := ∀ i, is i (A.obj i) ⟨a.U.obj i, a.A.obj i, a.u.hom i, a.ρ.hom i⟩

variable {𝒰 is}

abbrev Gen.family {X : BddFamily 𝒰 C} (a : ∀ i, Gen (J i) (X.obj i)) (epi : ∀ i, Epi (a i).ρ) (small : Tendsto ε 𝒰 (𝓝 0))
    (l : ∀ i, len (a i).U ≤ rank (a i).u + ε i) : Gen (famMap 𝒰 J) X :=
  haveI h : isBdd 𝒰 C fun i => (a i).U :=
    ⟨_, ((X.tendsto_len.add small).eventually_le_const (lt_add_one _)).mono fun i => ((l i).trans (add_le_add (rank_le_tgt _) le_rfl)).trans⟩
  ⟨⟨_, h⟩, ⟨fun i => (a i).A, h.imp fun _ h => h.mono fun i => le_trans (by simpa [len_obj (J i)] using len_le_of_epi (a i).ρ)⟩,
    BddFamily.homMk fun i => (a i).u, BddFamily.homMk fun i => (a i).ρ⟩

theorem tendsto_excess_bddFamily {X Y Z : BddFamily 𝒰 C} (j : X ⟶ Z) (h : Y ⟶ Z) : Tendsto (fun i => exc (j.hom i) (h.hom i)) 𝒰 (𝓝 (exc j h)) :=
  (BddFamily.tendsto_rank _).congr fun i => rank_map_π (BddFamily.eval 𝒰 _ i) j h

theorem Gen.tendsto_size {X} (a : Gen (famMap 𝒰 J) X) : Tendsto (fun i => 2 * len (a.U.obj i) - len ((J i).obj (a.A.obj i))) 𝒰 (𝓝 a.size) :=
  (a.U.tendsto_len.const_mul 2).sub ((famMap 𝒰 J).obj a.A).tendsto_len

theorem Gens.family (h : ∀ i, Gens (act i) y (is i) (ε i)) (small : Tendsto ε 𝒰 (𝓝 0)) :
    Gens (fun f : I → S => famNat 𝒰 fun i => act i (f i)) (fun _ => y) (Termwise 𝒰 is) 0 where
  epi m := ⟨fun _ _ e => BddFamily.hom_ext fun i => ((h i).epi (m i)).left_cancellation _ _ congr(($e).hom i)⟩
  desc g m z := by
    choose φ e using fun i => (h i).desc (g.hom i) (m i) congr(($z).hom i)
    exact ⟨BddFamily.homMk φ, BddFamily.hom_ext e⟩
  sum {A B D} f f' a b m n := by
    choose c k l p q le using fun i => (h i).sum (f.hom i) (f'.hom i) (m i) (n i)
    choose w v p p' using p
    choose w' v' q q' using q
    let d := Gen.family (X := (famMap 𝒰 E).obj D) c (fun i => (h i).epi (k i)) small l
    exact ⟨d, k, le_of_tendsto_of_tendsto' d.U.tendsto_len ((BddFamily.tendsto_rank d.u).add small) l,
      ⟨BddFamily.homMk w, BddFamily.homMk v, BddFamily.hom_ext p, BddFamily.hom_ext p'⟩, ⟨BddFamily.homMk w', BddFamily.homMk v', BddFamily.hom_ext q, BddFamily.hom_ext q'⟩,
      fun g => le_of_tendsto_of_tendsto' (BddFamily.tendsto_rank _) ((BddFamily.tendsto_rank _).add (BddFamily.tendsto_rank _)) fun i => le i (g.hom i)⟩
  ex {A Y Z θ} j k mono l := by
    have : Nonempty S := ⟨y⟩
    let r (i f) := exc (k.hom i) (j.hom i ≫ (act i f).app (A.obj i))
    have le (i f) : r i f ≤ max (⨆ f, r i f) θ := le_max_of_le_left (le_ciSup (f := r i) ⟨_, Set.forall_mem_range.2 fun _ => rank_le_src _⟩ f)
    have lim : Tendsto (fun i => max (⨆ f, r i f) θ) 𝒰 (𝓝 θ) := tendsto_order.2 ⟨fun _ h => .of_forall fun _ => lt_max_of_lt_right h, fun b lt => by
      choose f max using fun i => exists_near_max (r i) (fun _ => rank_le_src _) (half_pos (sub_pos.2 lt))
      exact ((tendsto_excess_bddFamily k _).eventually_lt_const (u := (θ + b) / 2) ((l f).trans_lt (by linarith))).mono fun i (h : r i (f i) < _) =>
        max_lt ((ciSup_le (max i)).trans_lt (by linarith)) lt⟩
    choose a m p q s using fun i => (h i).ex (A := A.obj i) (j.hom i) (k.hom i) ((BddFamily.eval 𝒰 _ i).map_mono j) (le i)
    let d := Gen.family (X := (famMap 𝒰 E).obj A) a (fun i => (h i).epi (m i)) small p
    exact ⟨d, m, le_of_tendsto_of_tendsto' d.U.tendsto_len ((BddFamily.tendsto_rank d.u).add small) p, le_of_tendsto_of_tendsto' (tendsto_excess_bddFamily k d.u) (lim.add small) q,
      le_of_tendsto_of_tendsto' ((Y.tendsto_len.const_mul 2).add (tendsto_excess_bddFamily j _)) ((d.tendsto_size.add (lim.const_mul 3)).add small) s⟩

def Descends.lift {K C : Type*} [Category K] [Abelian K] [SemiLength K] [Category C] [Abelian C] [SemiLength C] (E : K ⥤ C)
    {_ : PreservesFiniteLimits (E ⋙ Q C)} {_ : PreservesFiniteColimits (E ⋙ Q C)} (z) : Descends E (NullSerreQuotient.lift (E ⋙ Q C) z) :=
  ⟨fun _ => .refl _, fun _ => (Category.id_comp _).trans (Category.comp_id _).symm⟩

end FormsAsCovers.Sheaf.Fibre
