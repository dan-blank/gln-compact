import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.Forms

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
abbrev semidirectGaloisElement (f : ArithSemidirectProduct A) : padicAbsGaloisGroup p := ((f.right : A.G1) : padicAbsGaloisGroup p)

def conjOnKernel (f : ArithSemidirectProduct A) (v : X.F) : X.F := (f * SemidirectProduct.inl v * f⁻¹).left

theorem e3_inl_inj : Function.Injective (SemidirectProduct.inl : X.F →* ArithSemidirectProduct A) :=
  SemidirectProduct.inl_injective

theorem inl_conjOnKernel (f : ArithSemidirectProduct A) (v : X.F) :
    SemidirectProduct.inl (conjOnKernel f v) = f * SemidirectProduct.inl v * f⁻¹ := by
  apply SemidirectProduct.ext
  · simp [conjOnKernel]
  · simp [conjOnKernel]

theorem conjOnKernel_mul (f g : ArithSemidirectProduct A) (v : X.F) : conjOnKernel (f * g) v = conjOnKernel f (conjOnKernel g v) := by
  apply e3_inl_inj
  rw [inl_conjOnKernel, inl_conjOnKernel, inl_conjOnKernel]; simp only [mul_inv_rev, mul_assoc]

theorem conjOnKernel_one (v : X.F) : conjOnKernel (1 : ArithSemidirectProduct A) v = v := by
  apply e3_inl_inj
  rw [inl_conjOnKernel]; simp

theorem conjOnKernel_inv_conjOnKernel (f : ArithSemidirectProduct A) (v : X.F) : conjOnKernel f⁻¹ (conjOnKernel f v) = v := by
  rw [← conjOnKernel_mul, inv_mul_cancel, conjOnKernel_one]

def semidirectConjOnKernel (f : ArithSemidirectProduct A) : X.F →* X.F where
  toFun := conjOnKernel f
  map_one' := by
    apply e3_inl_inj
    rw [inl_conjOnKernel]; simp
  map_mul' a b := by
    apply e3_inl_inj
    rw [inl_conjOnKernel, map_mul, map_mul, inl_conjOnKernel, inl_conjOnKernel]; simp only [mul_assoc, inv_mul_cancel_left]

def conjKernelSubgroup (f : ArithSemidirectProduct A) (V : Subgroup X.F) : Subgroup X.F := V.comap (semidirectConjOnKernel f⁻¹)

theorem mem_conjKernelSubgroup (f : ArithSemidirectProduct A) (V : Subgroup X.F) (v : X.F) : v ∈ conjKernelSubgroup f V ↔ conjOnKernel f⁻¹ v ∈ V := Iff.rfl

theorem conjKernelSubgroup_mul (f g : ArithSemidirectProduct A) (V : Subgroup X.F) : conjKernelSubgroup (f * g) V = conjKernelSubgroup f (conjKernelSubgroup g V) := by
  ext v; simp only [mem_conjKernelSubgroup, mul_inv_rev, conjOnKernel_mul]

theorem conjKernelSubgroup_one (V : Subgroup X.F) : conjKernelSubgroup (1 : ArithSemidirectProduct A) V = V := by
  ext v; simp only [mem_conjKernelSubgroup, inv_one, conjOnKernel_one]

def e3_tr (f : ArithSemidirectProduct A) (w : X.F → ℂ_[p]) : X.F → ℂ_[p] :=
  fun v => chi p (semidirectGaloisElement f) * semidirectGaloisElement f • w (conjOnKernel f⁻¹ v)

theorem e3_tr_cond (f : ArithSemidirectProduct A) (V : Subgroup X.F) (w : X.F → ℂ_[p]) (v v' : X.F)
    (h : SemidirectProduct.inl v' = f * SemidirectProduct.inl v * f⁻¹) :
    (v' ∈ conjKernelSubgroup f V ↔ v ∈ V) ∧ e3_tr f w v' = chi p (semidirectGaloisElement f) * semidirectGaloisElement f • w v := by
  have hv : conjOnKernel f v = v' := e3_inl_inj (by rw [inl_conjOnKernel, h])
  subst hv
  simp only [mem_conjKernelSubgroup, conjOnKernel_inv_conjOnKernel, e3_tr, and_self]

open Classical in
def characterForm (T : Pre0 A) (V : Subgroup X.F) (w : X.F → ℂ_[p]) : T.KK :=
  if h : ∃ g, T.IsDifferentialFormOf V w g then h.choose else 0

def characterFormRatio (T : Pre0 A) (V : Subgroup X.F) (w w' : X.F → ℂ_[p]) : T.KK := characterForm T V w / characterForm T V w'

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
theorem e3_fd (hGal : GaloisTheoryStatement p) (T : Pre0 A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) :
    FiniteDimensional (RatFunc (Qb p)) (T.M V) := (hGal X A T V hV).1

theorem isForm_characterForm (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHoms A V) : T.IsDifferentialFormOf V w (characterForm T.toPre0 V w) := by
  have := e3_fd hGal T.toPre0 hV
  have he : ∃ g, T.IsDifferentialFormOf V w g := ((hOm X A T V hV).1 w hw).1.exists
  simp only [characterForm, dif_pos he]; exact he.choose_spec

theorem characterForm_eq_of_isForm (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHoms A V) {g : T.KK} (hg : T.IsDifferentialFormOf V w g) :
    characterForm T.toPre0 V w = g := by
  have := e3_fd hGal T.toPre0 hV
  exact ((hOm X A T V hV).1 w hw).1.unique (isForm_characterForm hGal hOm T hV hw) hg

theorem e3_res (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) {V V' : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) (hV' : IsOpen (V' : Set X.F)) (hle : V' ≤ V) {w : X.F → ℂ_[p]}
    (hw : w ∈ SurfaceWeightOneHoms A V) : w ∈ SurfaceWeightOneHoms A V' ∧ characterForm T.toPre0 V' w = characterForm T.toPre0 V w := by
  have := e3_fd hGal T.toPre0 hV
  have h := (((hOm X A T V hV).1 w hw).2 _ (isForm_characterForm hGal hOm T hV hw)).2.2.1 V' hV' hle
  exact ⟨h.1, characterForm_eq_of_isForm hGal hOm T hV' h.1 h.2⟩

def e3_S (T : Pre0 A) (V : Subgroup X.F) : Set T.KK :=
  {z | ∃ w ∈ SurfaceWeightOneHoms A V, ∃ w' ∈ SurfaceWeightOneHoms A V, z = characterFormRatio T V w w'}

theorem ratioField_eq_adjoin₂ (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) : T.KY V = IntermediateField.adjoin (Qb p) (e3_S T.toPre0 V) := by
  unfold Pre0.KY
  congr 1
  ext z
  constructor
  · rintro ⟨g, ⟨w, hw, hg⟩, g', ⟨w', hw', hg'⟩, rfl⟩
    exact ⟨w, hw, w', hw', by rw [characterFormRatio, characterForm_eq_of_isForm hGal hOm T hV hw hg, characterForm_eq_of_isForm hGal hOm T hV hw' hg']⟩
  · rintro ⟨w, hw, w', hw', rfl⟩
    exact ⟨_, ⟨w, hw, isForm_characterForm hGal hOm T hV hw⟩, _, ⟨w', hw', isForm_characterForm hGal hOm T hV hw'⟩, rfl⟩

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 MvPolynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
def e3_I (T : Pre0 A) : Type := {i : Subgroup X.F × (X.F → ℂ_[p]) × (X.F → ℂ_[p]) //
  IsOpen (i.1 : Set X.F) ∧ i.2.1 ∈ SurfaceWeightOneHoms A i.1 ∧ i.2.2 ∈ SurfaceWeightOneHoms A i.1 ∧ characterForm T i.1 i.2.2 ≠ 0}

def e3_ι (T T' : Pre0 A) (i : e3_I T) : T'.KK := characterFormRatio T' i.1.1 i.1.2.1 i.1.2.2

theorem e3_zero_iff (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T T' : Pre A) {W : Subgroup X.F}
    (hW : IsOpen (W : Set X.F)) (hS : T.SameRatioCurve T'.toPre0 W) {u : X.F → ℂ_[p]} (hu : u ∈ SurfaceWeightOneHoms A W) :
    characterForm T.toPre0 W u = 0 ↔ characterForm T'.toPre0 W u = 0 := by
  have h := hS 1 ![u] ![characterForm T.toPre0 W u] ![characterForm T'.toPre0 W u]
    (fun j => by
      fin_cases j
      exact ⟨hu, isForm_characterForm hGal hOm T hW hu, isForm_characterForm hGal hOm T' hW hu⟩) 1 (MvPolynomial.X 0) (isHomogeneous_X _ _)
  simpa using h

theorem e3_rel (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T T' : Pre A)
    (hgood : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧ T.SameRatioCurve T'.toPre0 W)
    (P : MvPolynomial (e3_I T.toPre0) (Qb p)) :
    aeval (e3_ι T.toPre0 T.toPre0) P = 0 ↔ aeval (e3_ι T.toPre0 T'.toPre0) P = 0 := by
  obtain ⟨n, f, _, P0, rfl⟩ := exists_fin_rename P
  rw [aeval_rename, aeval_rename]
  set N : Subgroup X.F := ⨅ j, (f j).1.1 with hNdef
  have hN : IsOpen (N : Set X.F) := by
    rw [hNdef, Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun j => (f j).2.1
  obtain ⟨W, hW, hWN, hS⟩ := hgood N hN
  have hWj : ∀ j, W ≤ (f j).1.1 := fun j => le_trans hWN (iInf_le _ j)
  set u : Fin n → X.F → ℂ_[p] := fun j => (f j).1.2.1
  set u' : Fin n → X.F → ℂ_[p] := fun j => (f j).1.2.2
  have hu : ∀ j, u j ∈ SurfaceWeightOneHoms A W := fun j => (e3_res hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.1).1
  have hu' : ∀ j, u' j ∈ SurfaceWeightOneHoms A W := fun j => (e3_res hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).1
  set a : Fin n → T.KK := fun j => characterForm T.toPre0 W (u j)
  set b : Fin n → T.KK := fun j => characterForm T.toPre0 W (u' j)
  set a' : Fin n → T'.KK := fun j => characterForm T'.toPre0 W (u j)
  set b' : Fin n → T'.KK := fun j => characterForm T'.toPre0 W (u' j)
  have hb : ∀ j, b j ≠ 0 := fun j => by
    show characterForm T.toPre0 W (u' j) ≠ 0
    rw [(e3_res hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).2]; exact (f j).2.2.2.2
  have hb' : ∀ j, b' j ≠ 0 := fun j => fun h => hb j ((e3_zero_iff hGal hOm T T' hW hS (hu' j)).2 h)
  have e1 : e3_ι T.toPre0 T.toPre0 ∘ f = fun j => a j / b j := by
    funext j
    simp only [Function.comp_apply, e3_ι, characterFormRatio, a, b, u, u']
    rw [(e3_res hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.1).2,
      (e3_res hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).2]
  have e2 : e3_ι T.toPre0 T'.toPre0 ∘ f = fun j => a' j / b' j := by
    funext j
    simp only [Function.comp_apply, e3_ι, characterFormRatio, a', b', u, u']
    have h1 : (f j).1.2.1 ∈ SurfaceWeightOneHoms A (f j).1.1 := (f j).2.2.1
    have h2 : (f j).1.2.2 ∈ SurfaceWeightOneHoms A (f j).1.1 := (f j).2.2.2.1
    rw [(e3_res hGal hOm T' (f j).2.1 hW (hWj j) h1).2, (e3_res hGal hOm T' (f j).2.1 hW (hWj j) h2).2]
  rw [e1, e2]
  set Q := homogenizeRatios P0 P0.totalDegree
  have k1 : aeval (fun j => a j / b j) P0 = 0 ↔ aeval (Sum.elim a b) Q = 0 := by
    rw [homogenizeRatios_eval P0 a b hb, mul_eq_zero, or_iff_right]
    exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hb j)
  have k2 : aeval (fun j => a' j / b' j) P0 = 0 ↔ aeval (Sum.elim a' b') Q = 0 := by
    rw [homogenizeRatios_eval P0 a' b' hb', mul_eq_zero, or_iff_right]
    exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hb' j)
  rw [k1, k2]
  have hQ : (rename (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n)) Q).IsHomogeneous (n * P0.totalDegree) :=
    (homogenizeRatios_hom P0).rename_isHomogeneous
  have key := hS (n + n) (fun i => Sum.elim u u' (finSumFinEquiv.symm i))
    (fun i => Sum.elim a b (finSumFinEquiv.symm i)) (fun i => Sum.elim a' b' (finSumFinEquiv.symm i))
    (fun i => by
      rcases finSumFinEquiv.symm i with j | j
      · exact ⟨hu j, isForm_characterForm hGal hOm T hW (hu j), isForm_characterForm hGal hOm T' hW (hu j)⟩
      · exact ⟨hu' j, isForm_characterForm hGal hOm T hW (hu' j), isForm_characterForm hGal hOm T' hW (hu' j)⟩)
    _ _ hQ
  rw [aeval_rename, aeval_rename] at key
  have c1 : ((fun i => Sum.elim a b (finSumFinEquiv.symm i)) ∘ (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n))) =
      Sum.elim a b := by funext i; simp
  have c2 : ((fun i => Sum.elim a' b' (finSumFinEquiv.symm i)) ∘ (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n))) =
      Sum.elim a' b' := by funext i; simp
  rw [c1, c2] at key
  exact key

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
theorem semidirectGaloisElement_mul (f g : ArithSemidirectProduct A) : semidirectGaloisElement (f * g) = semidirectGaloisElement f * semidirectGaloisElement g := by
  simp [semidirectGaloisElement]

theorem semidirectGaloisElement_one : semidirectGaloisElement (1 : ArithSemidirectProduct A) = 1 := by
  simp [semidirectGaloisElement]

theorem e3_tr_mul (f g : ArithSemidirectProduct A) (w : X.F → ℂ_[p]) : e3_tr (f * g) w = e3_tr f (e3_tr g w) := by
  funext v
  simp only [e3_tr, mul_inv_rev, conjOnKernel_mul, semidirectGaloisElement_mul, e3_chi_mul]
  rw [galois_smul_mul_padicComplex (semidirectGaloisElement f) (chi p (semidirectGaloisElement g)), e3_smul_chi, e3_smul_mul, mul_assoc]

theorem e3_tr_one (w : X.F → ℂ_[p]) : e3_tr (1 : ArithSemidirectProduct A) w = w := by
  funext v
  simp only [e3_tr, inv_one, conjOnKernel_one, semidirectGaloisElement_one, e3_chi_one, one_mul, e3_smul_one]

theorem e3_tr_inv (f : ArithSemidirectProduct A) (w : X.F → ℂ_[p]) : e3_tr f⁻¹ (e3_tr f w) = w := by
  rw [← e3_tr_mul, inv_mul_cancel, e3_tr_one]

theorem conjKernelSubgroup_inv_conjKernelSubgroup (f : ArithSemidirectProduct A) (V : Subgroup X.F) : conjKernelSubgroup f⁻¹ (conjKernelSubgroup f V) = V := by
  rw [← conjKernelSubgroup_mul, inv_mul_cancel, conjKernelSubgroup_one]

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
theorem e3_S_le (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) :
    e3_S T.toPre0 V ⊆ IntermediateField.adjoin (Qb p) (Set.range (e3_ι T.toPre0 T.toPre0)) := by
  rintro _ ⟨w, hw, w', hw', rfl⟩
  by_cases h : characterForm T.toPre0 V w' = 0
  · rw [characterFormRatio, h, div_zero]; exact zero_mem _
  · exact IntermediateField.subset_adjoin _ _ ⟨⟨(V, w, w'), hV, hw, hw', h⟩, rfl⟩

theorem e3_top (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) (hT : T.Tower) :
    IntermediateField.adjoin (Qb p) (Set.range (e3_ι T.toPre0 T.toPre0)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨V, hV, hz⟩ := hT z
  rw [ratioField_eq_adjoin₂ hGal hOm T hV] at hz
  exact (IntermediateField.adjoin_le_iff.2 (e3_S_le hGal hOm T hV)) hz

theorem e3_theta (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T T' : Pre A) (hT : T.Tower)
    (hgood : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧ T.SameRatioCurve T'.toPre0 W) :
    ∃ θ : T.KK →+* T'.KK, (∀ s : Qb p, θ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK s) ∧
      ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ u ∈ SurfaceWeightOneHoms A V, ∀ u' ∈ SurfaceWeightOneHoms A V,
        θ (characterFormRatio T.toPre0 V u u') = characterFormRatio T'.toPre0 V u u' := by
  obtain ⟨θ, h1, h2⟩ := e3_gl (K := Qb p) (e3_ι T.toPre0 T.toPre0) (e3_ι T.toPre0 T'.toPre0)
    (fun P => (e3_rel hGal hOm T T' hgood P).1) (fun P => (e3_rel hGal hOm T T' hgood P).2)
    (e3_top hGal hOm T hT)
  refine ⟨θ, h1, fun V hV u hu u' hu' => ?_⟩
  by_cases h : characterForm T.toPre0 V u' = 0
  · obtain ⟨W, hW, hWV, hS⟩ := hgood V hV
    have r1 := e3_res hGal hOm T hV hW hWV hu'
    have r2 := e3_res hGal hOm T' hV hW hWV hu'
    have h' : characterForm T'.toPre0 V u' = 0 := by
      rw [← r2.2]; exact (e3_zero_iff hGal hOm T T' hW hS r1.1).1 (by rw [r1.2]; exact h)
    rw [characterFormRatio, characterFormRatio, h, h', div_zero, div_zero, map_zero]
  · exact h2 ⟨(V, u, u'), hV, hu, hu', h⟩

theorem isOpen_conj_and_conj_form_mem (hConj : ConjugationStatement p) (T : Pre A) (f : ArithSemidirectProduct A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHoms A V) :
    IsOpen (conjKernelSubgroup f V : Set X.F) ∧ e3_tr f w ∈ SurfaceWeightOneHoms A (conjKernelSubgroup f V) := by
  obtain ⟨T', φ, -, -, -, -, hφOm, -, -⟩ := hConj X A T f
  have h := hφOm V (conjKernelSubgroup f V) w (e3_tr f w) hV (fun v v' hv => e3_tr_cond f V w v v' hv)
  exact ⟨h.1, h.2.1.2 hw⟩

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
theorem e3_uniq (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) (hT : T.Tower) (ψ1 ψ2 : T.KK →+* T.KK)
    (h0 : ∀ s : Qb p, ψ1 (algebraMap (Qb p) T.KK s) = ψ2 (algebraMap (Qb p) T.KK s))
    (h1 : ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ w ∈ SurfaceWeightOneHoms A V, ∀ w' ∈ SurfaceWeightOneHoms A V,
      ψ1 (characterFormRatio T.toPre0 V w w') = ψ2 (characterFormRatio T.toPre0 V w w')) : ψ1 = ψ2 := by
  let S : IntermediateField (Qb p) T.KK := Subfield.toIntermediateField (RingHom.eqLocusField ψ1 ψ2) h0
  have hS : IntermediateField.adjoin (Qb p) (Set.range (e3_ι T.toPre0 T.toPre0)) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact h1 i.1.1 i.2.1 i.1.2.1 i.2.2.1 i.1.2.2 i.2.2.2.1
  rw [e3_top hGal hOm T hT] at hS
  ext z
  exact hS IntermediateField.mem_top

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
theorem characterForm_conjKernelSubgroup_transport (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) (e : T.E)
    (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHoms A V) (hV' : IsOpen (conjKernelSubgroup (e : ArithSemidirectProduct A) V : Set X.F)) :
    characterForm T.toPre0 (conjKernelSubgroup (e : ArithSemidirectProduct A) V) (e3_tr (e : ArithSemidirectProduct A) w) =
      T.act e (characterForm T.toPre0 V w) * Dx (T.act e T.x) := by
  have := e3_fd hGal T.toPre0 hV
  have h := (((hOm X A T V hV).1 w hw).2 _ (isForm_characterForm hGal hOm T hV hw)).2.2.2.2 e (conjKernelSubgroup (e : ArithSemidirectProduct A) V)
    (e3_tr (e : ArithSemidirectProduct A) w) Dx hDx (fun v v' hv => e3_tr_cond (e : ArithSemidirectProduct A) V w v v' hv)
  exact characterForm_eq_of_isForm hGal hOm T hV' h.1 h.2

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
theorem isSurfaceGroup_geometric (X : Base p) : AbsoluteGrothendieck.DeterminantFactorization.IsProPSurfaceGroup₂ p X.F := ⟨X.hyp.1.2.2.1, Or.inl X.hyp.1.2.2.2.1⟩

theorem eq_one_of_pow_eq_one_surface (hGi : AbsoluteGrothendieck.DeterminantFactorization.SurfaceSubgroupFirstProperty p) (X : Base p) {y : X.F} {k : ℕ} (hk : 0 < k) (h : y ^ k = 1) :
    y = 1 := by
  by_contra hy
  exact (hGi X.F (isSurfaceGroup_geometric X) y hy).1 k hk h

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
theorem e3_int (hGal : GaloisTheoryStatement p) (T : Pre0 A) (z : T.KK) : IsIntegral (RatFunc (Qb p)) z := by
  obtain ⟨h1, h2, -⟩ := hGal X A T ⊤ isOpen_univ
  have : Algebra.IsIntegral (RatFunc (Qb p)) (T.M ⊤) := Algebra.IsIntegral.of_finite _ _
  exact isIntegral_trans (A := T.M ⊤) z (Algebra.IsIntegral.isIntegral z)

theorem point_mem_constants_of_coordinate_mem (hGal : GaloisTheoryStatement p) (T : Pre0 A) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC)
    (hio : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s))
    (hx : io T.x ∈ G.C') (z : T.KK) : io z ∈ G.C' := by
  have hC := G.C'_alg
  let j : RatFunc (Qb p) →+* G.CC := io.comp (algebraMap (RatFunc (Qb p)) T.KK)
  have hp : ∀ q : Polynomial (Qb p), j (algebraMap _ (RatFunc (Qb p)) q) ∈ G.C' := by
    intro q
    induction q using Polynomial.induction_on with
    | C a =>
      have : j (algebraMap _ (RatFunc (Qb p)) (Polynomial.C a)) = io (algebraMap (Qb p) T.KK a) := by
        rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK]; rfl
      rw [this, hio]; exact (G.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
    | monomial k a ha =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul]
      refine mul_mem ha ?_
      rw [RatFunc.algebraMap_X]; exact hx
  have hj : ∀ r, j r ∈ G.C' := fun r => by
    rw [← RatFunc.num_div_denom r, map_div₀]; exact div_mem (hp _) (hp _)
  obtain ⟨q, hqm, hq⟩ := e3_int hGal T z
  have hi : IsIntegral G.C' (io z) := by
    refine ⟨q.map (j.codRestrict G.C' hj), hqm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have := congrArg io hq
    rw [Polynomial.hom_eval₂, map_zero] at this
    exact this
  obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one G.C' _
    (IsAlgClosed.degree_eq_one_of_irreducible G.C' (minpoly.irreducible hi))
  rw [← ha]; exact a.2

variable {T : Pre A} {ac : ArithSemidirectProduct A →* RingAut T.KK} {φ : RatFunc (Qb p) →ₐ[Qb p] T.KK}
end
end AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
