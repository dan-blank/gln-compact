import GaussianModel.FormsAsCovers.HallTheorem.Gluing.Main
import GaussianModel.Ramanujan.Stability.Heart
import GaussianModel.Ramanujan.Stability.Mass
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Hall

open CategoryTheory Limits RamanujanBound Real Slicing

noncomputable section

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {C C' : Type*} [Category C] [Abelian C] [SemiLength C] [Category C'] [Abelian C'] [SemiLength C'] {a α δ : ℝ} {X Y Z V : D}

theorem Glue.exists_cover {σ : Slicing D} (x : σ.below (a + π) X) (y : σ.below a Y) (k : X ⟶ Y) :
    ∃ (W : D) (e : W ⟶ X), σ.below (a + π) W ∧ e ≫ k = 0 ∧ ∀ {S} (u : X ⟶ S), σ.above a S → e ≫ u = 0 → u = 0 := by
  obtain ⟨W, e, t⟩ := IsTri.cocone k
  exact ⟨W, e, t.isExt.below₁ x y, t.zero, fun u s z => by obtain ⟨v, rfl⟩ := t.desc u z; rw [y.perp s le_rfl v, comp_zero]⟩

theorem len_of_isTri (F : D ⥤ C) [F.IsHomological] {f : X ⟶ Y} {g : Y ⟶ Z} (t : IsTri f g) : len (F.obj Y) = rank (F.map f) + rank (F.map g) :=
  len_of_exact (F.map_distinguished_exact _ t.choose_spec)

variable [IsTriangulated D]

@[reducible] def cohomology (σ : Slicing D) (a : ℝ) : D ⥤ σ.Heart a where
  obj E := ⟨σ.slice a (a + π) E, σ.between_slice ..⟩
  map f := ObjectProperty.homMk (σ.sliceMap a (a + π) f)

instance (σ : Slicing D) : (cohomology σ a).Additive where

instance (σ : Slicing D) {K : Type*} [Ring K] [Linear K D] : (cohomology σ a).Linear K := ⟨fun f k => ObjectProperty.hom_ext _ <| by
  have : σ.loMap (a + π) (k • f) = k • σ.loMap (a + π) f := (σ.below_lo ..).hom_ext (by simp)
  change σ.hiMap a _ = k • σ.hiMap a _
  exact (σ.above_hi ..).hom_ext (by simp [this])⟩

instance (σ : Slicing D) : (cohomology σ a).IsHomological where
  exact T m := (ShortComplex.exact_iff_exact_up_to_refinements _).2 fun A x z => by
    replace z : x.hom ≫ σ.hiMap a (σ.loMap (a + π) T.mor₂) = 0 := congrArg (·.hom) z
    obtain ⟨d, t⟩ := (σ.isTri a (σ.lo (a + π) T.obj₂)).rot
    obtain ⟨W, e, low, zero, onto⟩ := Glue.exists_cover A.2.below ((σ.below_lo a _).shift 1) (x.hom ≫ d)
    obtain ⟨y, hy⟩ := t.lift (e ≫ x.hom) (by simpa using zero)
    obtain ⟨k, hk⟩ := (σ.isTri a _).lift (y ≫ σ.loMap (a + π) T.mor₂) (by rw [Category.assoc, ← π_hiMap, reassoc_of% hy, z, comp_zero])
    obtain ⟨W', e', low', zero', onto'⟩ := Glue.exists_cover low (σ.below_lo ..) k
    obtain ⟨u, hu⟩ := (isTri_of_mem m).lift (e' ≫ y ≫ σ.loι _ _) (by
      rw [Category.assoc, Category.assoc, ← loMap_ι, ← reassoc_of% hk, reassoc_of% zero', zero_comp])
    have hu : low'.lift u ≫ σ.loMap _ T.mor₁ = e' ≫ y := low'.hom_ext (by simpa using hu)
    refine ⟨⟨σ.hi a W', low'.between_hi a⟩, ObjectProperty.homMk (A.2.above.desc (e' ≫ e)), Preadditive.epi_of_cancel_zero _ fun {S} s h => ?_,
      ObjectProperty.homMk (σ.hiMap a (low'.lift u)), ObjectProperty.hom_ext _ ((σ.above_hi ..).hom_ext ?_)⟩
    · exact ObjectProperty.hom_ext _ (onto _ S.2.above (onto' _ S.2.above (by simpa using σ.hiπ a W' ≫= congrArg (·.hom) h)))
    · simpa [reassoc_of% hu] using! e' ≫= hy.symm

variable (σ σ' : Stability D)

instance instSemiLengthHeart : SemiLength (σ.Heart a) where
  len X := σ.rk (a + π / 2) X.obj
  len_nonneg _ := σ.rk_nonneg ..
  len_add S h := σ.rk_add (Heart.shortExact_iff.1 h).isExt (.inr (σ.rk_of_below S.X₁.2.below)) (.inl (σ.rk_of_above S.X₃.2.above))

theorem len_cohomology (E : D) : len ((cohomology σ.toSlicing a).obj E) = σ.rk (a + π / 2) E := (σ.rk_hi (a := a) _).trans (σ.rk_lo (a := a + π) E)

theorem exists_factor (a : ℝ) (f : X ⟶ Y) : ∃ (I : D) (p : X ⟶ I) (i : I ⟶ Y), p ≫ i = f ∧ rank ((cohomology σ.toSlicing a).map f) = σ.rk (a + π / 2) I ∧
    (∀ α ≥ a, σ.below α X → σ.below α I) ∧ ∀ α ≤ a + π, σ.above α Y → σ.above α I := by
  obtain ⟨Z, g, t⟩ := IsTri.cone f
  obtain ⟨I, i, s⟩ := IsTri.cocone (g ≫ σ.hiπ a Z)
  obtain ⟨p, q, r, rfl, -⟩ := t.octahedral_cocone (σ.isTri a Z) s
  refine ⟨I, p, i, rfl, ?_, fun α l b => r.isExt.below₂ b (σ.below_lo a Z).mono, fun α l b => s.isExt.above₁ b (σ.above_hi a Z)⟩
  obtain ⟨e, s⟩ := s.inv
  have x := rank_le_tgt ((cohomology σ.toSlicing a).map q); have y := rank_le_src ((cohomology σ.toSlicing a).map e)
  rw [len_cohomology, σ.rk_of_below (θ := a + π / 2) (σ.below_lo a Z)] at x
  rw [len_cohomology, σ.rk_of_above (θ := a + π / 2) ((σ.above_hi a Z).shift (θ := a + π) (-1))] at y
  rw [← len_cohomology, Functor.map_comp]
  have := rank_sylvester ((cohomology σ.toSlicing a).map p) ((cohomology σ.toSlicing a).map i)
  exact (rank_comp_le_mid ..).antisymm (by linarith [len_of_isTri (cohomology σ.toSlicing a) r, len_of_isTri (cohomology σ.toSlicing a) s])

variable {σ σ'} {F : D ⥤ C}

variable {θ φ η : ℝ}

end

end FormsAsCovers.Hall
