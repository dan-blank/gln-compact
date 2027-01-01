import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.AbelConverse.EtaWellDefined
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.VisiblePoints


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Lv
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0

noncomputable section
open AbsoluteGrothendieck.L0 (Eqv)
open AbsoluteGrothendieck.PointsSpecialisationsForms.Lv (form_add_padicInt)
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X}

theorem sectionBlock_beta_add_atEveryPrime (z : PtAtEveryPrime M) (a b : M.B) : z.β (a + b) = z.β a + z.β b := by
  simp only [PtAtEveryPrime.β, form_add_padicInt, map_add, mul_add, Finset.sum_add_distrib]

theorem sectionBlock_eqv_trans_atEveryPrime (z : PtAtEveryPrime M) {x x' x'' : z.G.CC} (h : Eqv z.β x x') (h' : Eqv z.β x' x'') :
    Eqv z.β x x'' := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨a + b, by rw [sectionBlock_beta_add_atEveryPrime]; ring⟩

theorem at_congr_of_eta_eq₂_atEveryPrime (z : PtAtEveryPrime M) {x x' : z.G.CC} (h : z.eta x' = z.eta x) (y : Fin (M.d + 1) → z.G.CC) :
    z.BlockHasPointAt x' y ↔ z.BlockHasPointAt x y := by
  simp only [PtAtEveryPrime.BlockHasPointAt, PtAtEveryPrime.E, h]

theorem etaAt_eq_of_reps₂_atEveryPrime (hcl : ClassesOfPointAtEveryPrime p) (z : PtAtEveryPrime M) {XX XX' : Finset z.G.CC} (h1 : z.Reps XX)
    (h2 : z.Reps XX') (y : Fin (M.d + 1) → z.G.CC) : z.etaAt XX y = z.etaAt XX' y := by
  classical
  have hE : ∀ x x', Eqv z.β x x' → z.m x' = z.m x ∧ z.eta x' = z.eta x := fun x =>
    ((hcl X M z).2.2.2.2.2.2.1 x).2.2.2.1
  have f1 : ∀ x ∈ XX, ∃ x0 ∈ XX', Eqv z.β x0 x := fun x hx => h2.2.2 x (h1.1 x hx)
  have f2 : ∀ x ∈ XX', ∃ x0 ∈ XX, Eqv z.β x0 x := fun x hx => h1.2.2 x (h2.1 x hx)
  choose f hf using f1
  choose g hg using f2
  funext i k
  simp only [PtAtEveryPrime.etaAt, Finset.sum_filter]
  refine Finset.sum_bij' (fun x hx => f x hx) (fun x hx => g x hx) (fun x hx => (hf x hx).1)
    (fun x hx => (hg x hx).1) ?_ ?_ ?_
  · intro x hx
    have e1 := (hg (f x hx) (hf x hx).1).2
    have e2 := (hf x hx).2
    exact h1.2.1 _ (hg _ (hf x hx).1).1 _ hx (sectionBlock_eqv_trans_atEveryPrime z e1 e2)
  · intro x hx
    have e1 := (hf (g x hx) (hg x hx).1).2
    have e2 := (hg x hx).2
    exact h2.2.1 _ (hf _ (hg x hx).1).1 _ hx (sectionBlock_eqv_trans_atEveryPrime z e1 e2)
  · intro x hx
    obtain ⟨hm, he⟩ := hE _ _ (hf x hx).2
    rw [at_congr_of_eta_eq₂_atEveryPrime z he.symm y, hm, he]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Lv



namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Lv
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0

noncomputable section
open AbsoluteGrothendieck.PointsSpecialisationsForms.Lv (fieldRange_eq_closure_fixSet_theta
  genOver_self_zero_X)
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X}

theorem exists_restriction_isometricAutFixing_atEveryPrime (hG : GaussFieldCocycleHypothesesAtEveryPrime p) (hp : 2 ≤ p) (z : PtAtEveryPrime M) (U : Subgroup (padicInertiaSubgroup p)) (hU : IsOpen (U : Set (padicInertiaSubgroup p)))
    (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (iK : K →+* ℂ_[p]) (hK : GaussFieldAbelConverse.IsFixedFieldOf U iK)
    (ι : GaussCompletion K M.d →+* z.G.CC) (hιn : ∀ f, ‖ι f‖ = ‖f‖) (hικ : ∀ c, ι (gaussCompletionConst K M.d c) = z.G.io (iK c))
    (hιθ : ∀ l, ι (gaussCompletionVar K M.d l) = z.G.θ l) :
    ∃ (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext (genOver_self_zero_X z.G))) (res : isometricAutFixing A.H →* A.U), GaussFieldAbelConverse.IsRes A res ∧ A.io = z.G.io ∧
      A.U = U ∧ (A.H : Set z.G.CC) = Set.range ι ∧ (∀ c, (∀ σ : isometricAutFixing A.H, σ.1 c = c) → c ∈ A.H) ∧
      ∀ σ : isometricAutFixing A.H, z.G.IsIsometricAutomorphismOver σ.1 ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) := by
  have hR := fieldRange_eq_closure_fixSet_theta z.G U K iK hK ι hιn hικ hιθ
  have hH : ι.fieldRange = Subfield.closure ((ι.fieldRange : Set z.G.CC) ∪ {0}) := by
    apply le_antisymm
    · intro a ha
      exact Subfield.subset_closure (Or.inl ha)
    refine Subfield.closure_le.2 ?_
    rintro a (ha | ha)
    · exact ha
    · rw [Set.mem_singleton_iff.1 ha]; exact ι.fieldRange.zero_mem
  have hle : ι.fieldRange ≤ z.G.FF := by
    intro a ha
    have h1 : a ∈ (ι.fieldRange : Set z.G.CC) := ha
    show a ∈ (z.G.FF : Set z.G.CC)
    rw [hR] at h1
    rw [z.G.FF_eq]
    refine closure_mono (Subfield.closure_mono (Set.union_subset_union_left _ ?_)) h1
    rintro _ ⟨b, -, rfl⟩
    exact (z.G.memIffMemRangeEmbedding _).2 ⟨b, rfl⟩
  let A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext (genOver_self_zero_X z.G)) :=
    { io := z.G.io, io_norm := z.G.io_norm, memIffMemRangeEmbedding := z.G.memIffMemRangeEmbedding, U := U, U_open := hU,
      H0 := ι.fieldRange, H0_eq := hR,
      x_alg := ⟨Polynomial.X, Polynomial.X_ne_zero, fun n => by
        rw [Polynomial.coeff_X]
        split_ifs
        · exact ι.fieldRange.one_mem
        · exact ι.fieldRange.zero_mem, Polynomial.eval_X⟩,
      H := ι.fieldRange, H_eq := hH, H_le := hle }
  obtain ⟨res, hres⟩ := (hG.res p z.G.CC _ A).1
  exact ⟨A, res, hres, rfl, rfl, ι.coe_fieldRange, (hG.ax1 p z.G.CC _ A res hp hres).2.1,
    fun σ => ⟨σ.2.1, fun a => hres σ a, fun k => σ.2.2 _ ⟨_, hιθ k⟩⟩⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Lv
