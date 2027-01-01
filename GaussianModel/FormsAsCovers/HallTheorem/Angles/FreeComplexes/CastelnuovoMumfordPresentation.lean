import GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.ConnectiveTruncation

noncomputable section

namespace FormsAsCovers.Hall.Angles.Free

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large

attribute [local instance] Abelian.hasFiniteBiproducts

variable {V G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] [DecidableEq G] [PartialOrder G] [IsOrderedAddMonoid G] {ω : V → G}
  [GradedRing (Deg ω)] [Height ω] {r : ℕ} {𝔸 : Axes (Deg ω) r} {R : Type} [Ring R] [BigLength R] {a b d : G}
  [Cells 𝔸] {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → MvPolynomial V ℤ} {X Y Z K : 𝔸.Mod R} {W T : Val R} {A B : Pencil ι (Val R)}
  {F : RankFn (𝔸.Mod R)}

theorem lin_comp (t : A.tgt ⟶ T) : lin 𝔸 d x A ≫ (O 𝔸 R d).map t = lin 𝔸 d x ⟨A.src, T, (A.map · ≫ t)⟩ := by simp [lin, Preadditive.sum_comp]

theorem comp_lin (s : W ⟶ A.src) : (O 𝔸 R _).map s ≫ lin 𝔸 d x A = lin 𝔸 d x ⟨W, A.tgt, (s ≫ A.map ·)⟩ := by simp [lin, Preadditive.comp_sum]

@[reassoc] theorem lin_comm (u : A.Hom B) : (O 𝔸 R _).map u.src ≫ lin 𝔸 d x B = lin 𝔸 d x A ≫ (O 𝔸 R d).map u.tgt := by
  rw [lin_comp, comp_lin]; simp only [lin, u.comm]

variable [Split R]

variable (𝔸 a) in
theorem isTri_kernel (e : W ⟶ T) [Epi e] : IsTri ((O 𝔸 R a).map (kernel.ι e)) ((O 𝔸 R a).map e) :=
  isTri_O 𝔸 (S := .mk _ _ (kernel.condition e)) ⟨ShortComplex.exact_kernel e⟩ a

instance (e : W ⟶ T) [Epi e] : IsSplitEpi ((O 𝔸 R a).map e) := by
  obtain ⟨h, t⟩ := (isTri_kernel 𝔸 a e).rot
  obtain ⟨s, w⟩ := t.lift (𝟙 _) (eq_zero_of_hrank _ (nonpos_iff_eq_zero.1 ((hrank_le_tgt ..).trans
    ((cohomologyLength_shift_obj ..).trans (cohomologyLength_O_of_ne_zero _ (le_add_ρ 𝔸 le_rfl) (by simp))).le)))
  exact ⟨s, w⟩

theorem r_desc {f : X ⟶ Y} {g : Y ⟶ Z} (z : f ≫ g = 0) (h : F.r f + F.r g = F.dim Y) {k : K ⟶ Y} (i : X ⟶ K) (e : i ≫ k = f) :
    F.r k = F.r f + F.r (k ≫ g) := by
  have := F.frobenius i k g
  rw [reassoc_of% e, e, z, F.zero] at this
  linarith [F.sylvester k g]

theorem Reg.cone {p : (O 𝔸 R a).obj W ⟶ Y} {q : Y ⟶ Z} (h : Reg (Cells.ρ 𝔸) a Y.obj) (t : IsTri p q) (o : hrank p.hom a 0 = Y.obj.hl a 0) :
    ∀ b, ∀ j ≥ (0 : ℤ), a ≤ b + Cells.ρ 𝔸 → a ≤ b + j • 𝔸.h → Z.obj.hl b j = 0 := by
  have k : Reg (Cells.ρ 𝔸) a Z.obj := fun b j p l m => by
    simpa [h b j p l m, cohomologyLength_O_of_ne_zero W l (show j + 1 ≠ 0 by omega)] using homology_length_cone_le t.isExt b j
  intro b j p l m
  obtain rfl | p := p.eq_or_lt
  exacts [Cells.generate k (cohomologyLength_cone_zero t o (cohomologyLength_O_of_ne_zero W (le_add_ρ 𝔸 le_rfl) one_ne_zero)) b (by simpa using m), k b j p l m]

theorem Reg.onto {p : (O 𝔸 R a).obj W ⟶ Y} (h : Reg (Cells.ρ 𝔸) a Y.obj) (o : hrank p.hom a 0 = Y.obj.hl a 0) (g : IsGood d F) (l : a ≤ d + 𝔸.h) :
    F.r p = F.dim Y :=
  have ⟨_, _, t⟩ := IsTri.cone p
  F.onto t (g.low _ fun b m j k => h.cone t o b j k (le_add_ρ 𝔸 (l.trans m)) (le_add_of_le_of_nonneg (l.trans m) (zsmul_nonneg Cells.h_nonneg k)))

theorem Connective.reg (h : Connective d Y) : Reg (Cells.ρ 𝔸) d Y.obj := fun b j p l _ => h b l j p

end FormsAsCovers.Hall.Angles.Free
