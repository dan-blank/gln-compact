import ArtinConjecture.SolubleLayers.TwistPolynomials.RankBound.Lemmas

namespace ArtinSoluble.G.TwistRankBound
open Matrix Charts Function

variable {K K' I J W σ : Type} [Field K] [Field K'] [IsAlgClosed K] [Uncountable K] [IsAlgClosed K'] [Uncountable K']
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype W] [DecidableEq W] [Finite σ] {r : ℕ} {c : W → W}

theorem invol_sum (hc : Involutive c) : Involutive (Sum.map (id : I → I) c) := by rintro (a | a) <;> simp [hc _]

theorem univ_transpose {U : Pair W K'} (hU : IsUniv c r U) : IsUniv c r fun e => (U e)ᵀ := by
  have k : ∀ H : Pair W K', SkewPair c r H → SkewPair c r fun e => (H e)ᵀ := fun H h =>
    ⟨fun e a b => h.skew e b a, (rank_transpose (diff H)).trans_le h.rank⟩
  exact ⟨k _ hU.1, fun H h => (hU.spec _ (k H h)).comp fun x : Bool × W × W => (x.1, x.2.swap)⟩

theorem regauge (h2 : (2 : K') ≠ 0) (hr : Even r) (en : enough r ≤ Fintype.card I) {U : Pair I K'} (hU : IsUniv id r U)
    {G : Pair I K} {S : Sp K K'} (s : ∀ e, S.M (G e) (U e)) {y : σ → K} {y' : σ → K'} (sy : ∀ s, S.R (y s) (y' s))
    (h : InC r (polys G)) : ∃ (S : Sp K K') (d : Bool → I → K), (∀ s, S.R (y s) (y' s)) ∧ (∀ e i, S.R (d e i) 1) ∧
      (diff fun e => gauge (d e) (G e)).rank ≤ r := by
  have hi : Involutive (id : I → I) := fun _ => rfl
  have g := hU.general h2 hi hr (by simpa using en)
  obtain ⟨G', h1, h3, sp⟩ := g.exists_pair (y := Sum.elim (ents G) y) (y' := Sum.elim (ents U) y') h (S.spec (by
    rintro (x | x | x); exacts [(s _).pminor _, s _ _ _, sy x]))
  obtain ⟨T, hT⟩ := Sp.of_spec sp
  suffices ∀ e, ∃ d : I → K, (∀ i, T.R (d i) 1) ∧ gauge d (G e) = G' e by
    choose d a b using this
    exact ⟨T, d, fun s => hT (.inr (.inr s)), a, by rwa [funext b]⟩
  intro e
  have t : T.M (G e) (U e) := fun a b => hT (.inr (.inl (e, a, b)))
  have t' : T.M (G' e) (U e) := fun a b => hT (.inl (e, a, b))
  obtain ⟨i, j, k, n1, n2, n3⟩ := (Fintype.two_lt_card_iff (α := I)).1 (by unfold enough at en; omega)
  obtain ⟨d, hd, q | q⟩ := hartfiel_loewy (G := G' e) ((g.rigid e).of_spec (T.spec t.pminor)) (funext fun J => congrFun h1 (e, J))
  · refine ⟨fun a => d a / d i, fun a => ?_, by rw [q]; ext; simp only [gauge, of_apply]; field_simp [hd i]⟩
    by_cases n : i = a
    · simpa [n, hd] using Sp.R.one
    have u : U e a i ≠ 0 := hU.ne_zero hi e n
    have := (t' a i).div (t a i) u
    rwa [div_self u, show G' e a i / G e a i = d a / d i by
      simp only [q, gauge, of_apply]; field_simp [(t a i).ne_zero u]] at this
  · refine (hU.cycle_ne h2 hi e ⟨n1, n2, n3, n1, n2, n3⟩
      ((((t' i j).mul (t' j k)).mul (t' k i)).unique (((t j i).mul (t k j)).mul (t i k)) ?_)).elim
    simp only [q, gauge, of_apply, transpose_apply]; field_simp [hd i, hd j, hd k]

theorem free (hc : Involutive c) (hr : Even r) {U : Pair ((Fin r ⊕ W) ⊕ W) K'} (hU : IsUniv (Sum.map id c) r U)
    {G : Pair _ K} (s : Spec (ents G) (ents U)) (h : (diff G).toBlocks₁₁.rank ≤ r) :
    (diff G).toBlocks₁₁.rank = r ∧ Free G := by
  let C : Matrix ((Fin r ⊕ W) ⊕ W) ((Fin r ⊕ W) ⊕ W) K' :=
    fromBlocks 0 (-of fun a y => if .inr (c y) = a then 1 else 0) (of fun y a => if .inr y = a then 1 else 0) 0
  have hC : IsSkew (Sum.map id c) C := by rintro (a | a) (b | b) <;> simp [C, hc _]
  let H : Pair _ K' := fun e => U e - U false + C
  have dH : diff H = diff U := by simp only [diff, H]; abel
  obtain ⟨S, hS⟩ := Sp.of_spec (s.trans (hU.spec H ⟨fun e a b => by
    simp only [H, Matrix.add_apply, Matrix.sub_apply, hU.skew _ a b, hC a b]; ring, dH ▸ hU.rank⟩))
  have sG : ∀ e, S.M (G e) (H e) := fun e a b => hS (e, a, b)
  have sD : S.M (diff G) (diff U) := dH ▸ (sG false).sub (sG true)
  have inj : Injective (Sum.inl ∘ Sum.inl : Fin r → (Fin r ⊕ W) ⊕ W) := Sum.inl_injective.comp Sum.inl_injective
  have n := hU.det_ne (invol_sum hc) hr (Fintype.card_fin r) inj inj
  have rk : (diff G).toBlocks₁₁.rank = r :=
    h.antisymm ((le_rank_iff _ _).2 ⟨.inl, .inl, (sD.submatrix _ _).det.ne_zero n⟩)
  have sN : S.M (fromRows ((diff G).toBlocks₁₁.submatrix .inl id) (G false).toBlocks₂₁)
      (fromBlocks ((diff U).submatrix (.inl ∘ .inl) (.inl ∘ .inl)) (diff U).toBlocks₁₁.toBlocks₁₂ 0 1) := by
    rintro (a | a) b
    · cases b <;> exact sD _ _
    · have := sG false (.inr a) (.inl b)
      cases b <;> simpa [H, C, Matrix.one_apply, toBlocks₂₁] using this
  have := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (G false).toBlocks₂₁.mulVecLin.domRestrict (LinearMap.ker (diff G).toBlocks₁₁.mulVecLin))
    (by simpa [rk] using rank_null (diff G).toBlocks₁₁)).1 ((injective_iff_map_eq_zero _).2 fun v hv =>
      Subtype.ext (eq_zero_of_mulVec_eq_zero (sN.det.ne_zero (by simpa using n)) (by
        ext (a | a); exacts [congrFun v.2 (.inl a), congrFun hv a])))
  exact ⟨rk, fun x => let ⟨v, e⟩ := this x; ⟨v, v.2, e⟩⟩

abbrev cut (k : J → I) (G : Pair (I ⊕ W) K) : Pair (J ⊕ W) K := fun e => (G e).submatrix (Sum.map k id) (Sum.map k id)

variable (r I W) in
def Large : Prop := enough r ≤ Fintype.card I ∧ 201 * (r + Fintype.card W) + 100 ≤ Fintype.card I

variable {U : Pair (I ⊕ W) K'} {G : Pair (I ⊕ W) K}

theorem exists_low (h2 : (2 : K') ≠ 0) (hc : Involutive c) (hr : Even r) (big : Large I W r) (hU : IsUniv (Sum.map id c) r U)
    (sp : Spec (ents G) (ents U)) (rk : (diff G).toBlocks₁₁.rank ≤ r) (m : Bool → W → ℤ) (π : W → σ)
    (h : ∀ s : σ → K, (∀ e (m : W → ℤ), (den (G e) fun y => m y * s (π y)).det ≠ 0) →
      InC r (polys fun e => sl (G e) fun y => m e y * s (π y))) :
    ∃ k : Fin r ⊕ W → I, (diff (cut k G)).toBlocks₁₁.rank = r ∧ Free (cut k G) ∧ (Free fun e => (cut k G e)ᵀ) ∧
      ∀ s : σ → K, Low (cut k G) fun e y => m e y * s (π y) := by
  obtain ⟨s, gen⟩ := exists_generic (σ' := σ) (ents G)
  obtain ⟨S, hS⟩ := Sp.of_spec (gen K' _ 0 sp)
  have sG : ∀ e, S.M (G e) (U e) := fun e a b => hS (.inl (e, a, b))
  have s0 : ∀ (m : W → ℤ) y, S.R (m y * s (π y)) 0 := fun m y => by simpa using (Sp.R.int (m y)).mul (hS (.inr (π y)))
  have hV := hU.submatrix (invol_sum hc) Sum.inl_injective (c' := id) fun _ => rfl
  let H : Pair I K := fun e => sl (G e) fun y => m e y * s (π y)
  have sH : ∀ e, S.M (H e) ((U e).submatrix .inl .inl) := fun e => by
    have := (sG e).sl (s0 (m e)) (by simp [den])
    rwa [show sl (U e) (fun _ => 0) = (U e).toBlocks₁₁ by simp [sl, mid]] at this
  obtain ⟨T, d, -, d1, hd⟩ := regauge h2 hr big.1 hV sH hS (h s fun e m => (sG e).den_ne (s0 m))
  have d0 := fun e i => (d1 e i).ne_zero one_ne_zero
  have r1 : (H false - gauge (d true / d false) (H true)).rank ≤ r := by
    rw [show H false - gauge (d true / d false) (H true) =
      diagonal (d false)⁻¹ * (diff fun e => gauge (d e) (H e)) * diagonal (d false) by
        ext a b; simp [gauge, diff]; field_simp [d0 false a, d0 false b]]
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hd)
  have r2 : ∀ e, ((G e).toBlocks₁₁ - H e).rank ≤ Fintype.card W := fun e => by
    simp only [H, sl, sub_sub_cancel]; exact (rank_mul_le_right _ _).trans (rank_le_card_height _)
  have tri : ∀ {A B C : Matrix I I K} {a b}, (A - B).rank ≤ a → (B - C).rank ≤ b → (A - C).rank ≤ a + b := fun h h' => by
    simpa using (rank_add _ _).trans (add_le_add h h')
  have r3 : ((G false).toBlocks₁₁ - (G true).toBlocks₁₁).rank ≤ r := rk
  have q0 : ∀ i, (d true / d false) i ≠ 0 := fun i => div_ne_zero (d0 _ i) (d0 _ i)
  obtain ⟨k, hk⟩ := exists_const (J := Fin r ⊕ W) hV (sH true) q0
    (tri (tri (tri ((rank_swap _ _).trans (r2 true)) ((rank_swap _ _).trans r3)) (r2 false)) r1)
    (by have := big.2; simp; omega)
  have hU' : IsUniv (Sum.map id c) r (cut k U) :=
    hU.submatrix (invol_sum hc) (k.injective.sumMap injective_id) (by rintro (a | a) <;> rfl)
  have sp' : Spec (ents (cut k G)) (ents (cut k U)) := S.spec fun _ => sG _ _ _
  have rk' : (diff (cut k G)).toBlocks₁₁.rank ≤ r := (rank_submatrix_le (diff G).toBlocks₁₁ k k).trans rk
  obtain ⟨f1, f2⟩ := free hc hr hU' sp' rk'
  refine ⟨k, f1, f2, (free (G := fun e => (cut k G e)ᵀ) hc hr (univ_transpose hU') (S.spec fun _ => sG _ _ _)
    ((rank_transpose (diff (cut k G)).toBlocks₁₁).trans_le rk')).2, fun s' n => ?_⟩
  obtain ⟨S', hS'⟩ := Sp.of_spec (gen K _ s' (.refl _))
  have t : ∀ e, S'.M (H e) (sl (G e) fun y => m e y * s' (π y)) := fun e =>
    Sp.M.sl (fun a b => hS' (.inl (e, a, b))) (fun y => (Sp.R.int _).mul (hS' (.inr (π y)))) (n e)
  rw [f1, show (diff fun e => sl (cut k G e) fun y => m e y * s' (π y)) =
    (diff fun e => sl (G e) fun y => m e y * s' (π y)).submatrix k k from rfl]
  refine (((t false).sub (t true)).submatrix k k).rank_le.trans
    ((congrArg Matrix.rank ?_).trans_le ((rank_submatrix_le _ k k).trans r1))
  ext a b
  simp only [submatrix_apply, Matrix.sub_apply, gauge, of_apply, hk a b, mul_div_cancel_left₀ _ (q0 _)]

theorem slopes_eq (h2 : (2 : K') ≠ 0) (hc : Involutive c) (hr : Even r) (big : Large I W r) (hU : IsUniv (Sum.map id c) r U)
    (m : Bool → W → ℤ) (h : ∀ s : K', (∀ e (m : W → ℤ), (den (U e) fun y => m y * s).det ≠ 0) →
      InC r (polys fun e => sl (U e) fun y => m e y * s)) (y) : (m false y : K') = m true y := by
  obtain ⟨k, f1, f2, f3, l⟩ := exists_low h2 hc hr big hU (.refl _) ((rank_submatrix_le (diff U) .inl .inl).trans hU.rank) m
    (fun _ => ()) fun s => h (s ())
  refine congrFun (eq_of_low (G := cut k U) (t := fun e y => (m e y : K')) (fun x => ?_) f2 f3 ?_) y
  · rw [show (x • fun e y => (m e y : K')) = fun e y => m e y * x by ext; simp [mul_comm]]
    exact l fun _ => x
  · rw [f1]; exact (rank_submatrix_le (diff U) (Sum.map k id) (Sum.map k id)).trans hU.rank

end ArtinSoluble.G.TwistRankBound
