import ArtinConjecture.AllFieldsProofs.RankInduction.LocalPresentation.GeneratorValues

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.ErasingSubstitution
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ}

def IsGen (L : ∀ v : WildPrime F, LocBasis v.1) : LCo F n → Prop
  | .par .w => True
  | .par (.δ v g _) => ∃ i, g = (L v).g i
  | .t _ => True
  | .c v g _ => g = (L v).s ∨ ∃ i, g = (L v).g i

section
variable {B : Type} [CommRing B] [IsLocalRing B]

theorem Loc.eq_of_gens (hp : (p : B) ∈ maximalIdeal B) (sep : IsHausdorff (maximalIdeal B) B) (L : ∀ v : WildPrime F, LocBasis v.1)
    {P P' : Loc F n B} (hP : IsLoc P) (hP' : IsLoc P') (r : ∀ a, P.co a ∈ maximalIdeal B) (r' : ∀ a, P'.co a ∈ maximalIdeal B)
    (h : ∀ a, IsGen L a → P.co a = P'.co a) : P = P' := by
  have hw : P.w = P'.w := h (.par .w) trivial
  have ht : P.t = P'.t := funext fun j => h (.t j) trivial
  have hc (v : WildPrime F) (g : Dec v.1) (hg : g = (L v).s ∨ ∃ i, g = (L v).g i) : P.c v g = P'.c v g := by
    rw [← Rep.of_val (P.c v g), ← Rep.of_val (P'.c v g)]
    exact congrArg ElementCoordinate.of (funext fun a => h (.c v g a) hg)
  refine Loc.ext hw (funext fun v => ?_) ht (funext fun v => ?_)
  · have e (k : Fin (n + 1)) : (fun g => P.δ v g k) = fun g => P'.δ v g k := by
      refine char_eq hp sep (L v) (hP.chr v k) (hP'.chr v k) (fun g => r (.par (.δ v g k))) (fun g => r' (.par (.δ v g k))) fun i => ?_
      have := h (.par (.δ v ((L v).g i) k)) ⟨i, rfl⟩
      simpa [Loc.co, Par.co] using this
    funext g k
    exact congrFun (e k) g
  · have h2 : ArtinAllFields.EF.RankInduction₂.IsHom P.t (P'.c v) := by rw [ht]; exact hP'.comp v
    exact comp_eq hp sep (L v) (hP.comp v) h2 (fun g a => r (.c v g a)) (fun g a => r' (.c v g a))
      (hc v _ (.inl rfl)) fun i => hc v _ (.inr ⟨i, rfl⟩)

end

section
variable {B : Type} [CommRing B] [IsCNL B]

omit [Fact p.Prime] in
theorem p_mem (O : Type) [CommRing O] [IsScal p O] [Algebra O B] [AnalyticLocalRing O B] : (p : B) ∈ maximalIdeal B := by
  have := AnalyticLocalRing.loc (O := O) (B := B)
  rw [← map_natCast (algebraMap O B) p]
  exact map_nonunit (algebraMap O B) _ IsScal.p_mem

variable {O : Type} [CommRing O] [IsScal p O] [Algebra O B] [AnalyticLocalRing O B]

omit [IsScal p O] [IsCNL B] [AnalyticLocalRing O B] in
theorem coord_map_universalLocal (f : 𝕃 O F n →ₐ[O] B) (a : LCo F n) : ((uL O F n).map f).co a = f (Ser.X O a) := by
  rw [Rep.loc_co_map, uL, Rep.loc_co_of]

end

end ArtinAllFieldsProofs.ErasingSubstitution
