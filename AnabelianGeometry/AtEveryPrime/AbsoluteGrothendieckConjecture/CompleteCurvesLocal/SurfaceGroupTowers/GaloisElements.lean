import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.GaloisElements
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.Forms


namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

abbrev semidirectGaloisElementAtEveryPrime (f : ArithSemidirectProductAtEveryPrime A) : padicAbsGaloisGroup p := ((f.right : A.G1) : padicAbsGaloisGroup p)

def conjOnKernelAtEveryPrime (f : ArithSemidirectProductAtEveryPrime A) (v : X.F) : X.F := (f * SemidirectProduct.inl v * f⁻¹).left

theorem e3_inl_inj_atEveryPrime : Function.Injective (SemidirectProduct.inl : X.F →* ArithSemidirectProductAtEveryPrime A) :=
  SemidirectProduct.inl_injective

theorem inl_conjOnKernel_atEveryPrime (f : ArithSemidirectProductAtEveryPrime A) (v : X.F) :
    SemidirectProduct.inl (conjOnKernelAtEveryPrime f v) = f * SemidirectProduct.inl v * f⁻¹ := by
  apply SemidirectProduct.ext
  · simp [conjOnKernelAtEveryPrime]
  · simp [conjOnKernelAtEveryPrime]

theorem conjOnKernel_mul_atEveryPrime (f g : ArithSemidirectProductAtEveryPrime A) (v : X.F) : conjOnKernelAtEveryPrime (f * g) v = conjOnKernelAtEveryPrime f (conjOnKernelAtEveryPrime g v) := by
  apply e3_inl_inj_atEveryPrime
  rw [inl_conjOnKernel_atEveryPrime, inl_conjOnKernel_atEveryPrime, inl_conjOnKernel_atEveryPrime]; simp only [mul_inv_rev, mul_assoc]

theorem conjOnKernel_one_atEveryPrime (v : X.F) : conjOnKernelAtEveryPrime (1 : ArithSemidirectProductAtEveryPrime A) v = v := by
  apply e3_inl_inj_atEveryPrime
  rw [inl_conjOnKernel_atEveryPrime]; simp

theorem conjOnKernel_inv_conjOnKernel_atEveryPrime (f : ArithSemidirectProductAtEveryPrime A) (v : X.F) : conjOnKernelAtEveryPrime f⁻¹ (conjOnKernelAtEveryPrime f v) = v := by
  rw [← conjOnKernel_mul_atEveryPrime, inv_mul_cancel, conjOnKernel_one_atEveryPrime]

def semidirectConjOnKernelAtEveryPrime (f : ArithSemidirectProductAtEveryPrime A) : X.F →* X.F where
  toFun := conjOnKernelAtEveryPrime f
  map_one' := by
    apply e3_inl_inj_atEveryPrime
    rw [inl_conjOnKernel_atEveryPrime]; simp
  map_mul' a b := by
    apply e3_inl_inj_atEveryPrime
    rw [inl_conjOnKernel_atEveryPrime, map_mul, map_mul, inl_conjOnKernel_atEveryPrime, inl_conjOnKernel_atEveryPrime]; simp only [mul_assoc, inv_mul_cancel_left]

def conjKernelSubgroupAtEveryPrime (f : ArithSemidirectProductAtEveryPrime A) (V : Subgroup X.F) : Subgroup X.F := V.comap (semidirectConjOnKernelAtEveryPrime f⁻¹)

theorem mem_conjKernelSubgroup_atEveryPrime (f : ArithSemidirectProductAtEveryPrime A) (V : Subgroup X.F) (v : X.F) : v ∈ conjKernelSubgroupAtEveryPrime f V ↔ conjOnKernelAtEveryPrime f⁻¹ v ∈ V := Iff.rfl

theorem conjKernelSubgroup_mul_atEveryPrime (f g : ArithSemidirectProductAtEveryPrime A) (V : Subgroup X.F) : conjKernelSubgroupAtEveryPrime (f * g) V = conjKernelSubgroupAtEveryPrime f (conjKernelSubgroupAtEveryPrime g V) := by
  ext v; simp only [mem_conjKernelSubgroup_atEveryPrime, mul_inv_rev, conjOnKernel_mul_atEveryPrime]

theorem conjKernelSubgroup_one_atEveryPrime (V : Subgroup X.F) : conjKernelSubgroupAtEveryPrime (1 : ArithSemidirectProductAtEveryPrime A) V = V := by
  ext v; simp only [mem_conjKernelSubgroup_atEveryPrime, inv_one, conjOnKernel_one_atEveryPrime]

def e3_tr_atEveryPrime (f : ArithSemidirectProductAtEveryPrime A) (w : X.F → ℂ_[p]) : X.F → ℂ_[p] :=
  fun v => chi p (semidirectGaloisElementAtEveryPrime f) * semidirectGaloisElementAtEveryPrime f • w (conjOnKernelAtEveryPrime f⁻¹ v)

theorem e3_tr_cond_atEveryPrime (f : ArithSemidirectProductAtEveryPrime A) (V : Subgroup X.F) (w : X.F → ℂ_[p]) (v v' : X.F)
    (h : SemidirectProduct.inl v' = f * SemidirectProduct.inl v * f⁻¹) :
    (v' ∈ conjKernelSubgroupAtEveryPrime f V ↔ v ∈ V) ∧ e3_tr_atEveryPrime f w v' = chi p (semidirectGaloisElementAtEveryPrime f) * semidirectGaloisElementAtEveryPrime f • w v := by
  have hv : conjOnKernelAtEveryPrime f v = v' := e3_inl_inj_atEveryPrime (by rw [inl_conjOnKernel_atEveryPrime, h])
  subst hv
  simp only [mem_conjKernelSubgroup_atEveryPrime, conjOnKernel_inv_conjOnKernel_atEveryPrime, e3_tr_atEveryPrime, and_self]

open Classical in
def characterFormAtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) (w : X.F → ℂ_[p]) : T.KK :=
  if h : ∃ g, T.IsDifferentialFormOf V w g then h.choose else 0

def characterFormRatioAtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) (w w' : X.F → ℂ_[p]) : T.KK := characterFormAtEveryPrime T V w / characterFormAtEveryPrime T V w'

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3



namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem e3_fd_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (T : Pre0AtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) :
    FiniteDimensional (RatFunc (Qb p)) (T.M V) := (hGal X A T V hV).1

theorem isForm_characterForm_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHomsAtEveryPrime A V) : T.IsDifferentialFormOf V w (characterFormAtEveryPrime T.toPre0AtEveryPrime V w) := by
  have := e3_fd_atEveryPrime hGal T.toPre0AtEveryPrime hV
  have he : ∃ g, T.IsDifferentialFormOf V w g := ((hOm X A T V hV).1 w hw).1.exists
  simp only [characterFormAtEveryPrime, dif_pos he]; exact he.choose_spec

theorem characterForm_eq_of_isForm_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHomsAtEveryPrime A V) {g : T.KK} (hg : T.IsDifferentialFormOf V w g) :
    characterFormAtEveryPrime T.toPre0AtEveryPrime V w = g := by
  have := e3_fd_atEveryPrime hGal T.toPre0AtEveryPrime hV
  exact ((hOm X A T V hV).1 w hw).1.unique (isForm_characterForm_atEveryPrime hGal hOm T hV hw) hg

theorem e3_res_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V V' : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) (hV' : IsOpen (V' : Set X.F)) (hle : V' ≤ V) {w : X.F → ℂ_[p]}
    (hw : w ∈ SurfaceWeightOneHomsAtEveryPrime A V) : w ∈ SurfaceWeightOneHomsAtEveryPrime A V' ∧ characterFormAtEveryPrime T.toPre0AtEveryPrime V' w = characterFormAtEveryPrime T.toPre0AtEveryPrime V w := by
  have := e3_fd_atEveryPrime hGal T.toPre0AtEveryPrime hV
  have h := (((hOm X A T V hV).1 w hw).2 _ (isForm_characterForm_atEveryPrime hGal hOm T hV hw)).2.2.1 V' hV' hle
  exact ⟨h.1, characterForm_eq_of_isForm_atEveryPrime hGal hOm T hV' h.1 h.2⟩

def e3_S_atEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) : Set T.KK :=
  {z | ∃ w ∈ SurfaceWeightOneHomsAtEveryPrime A V, ∃ w' ∈ SurfaceWeightOneHomsAtEveryPrime A V, z = characterFormRatioAtEveryPrime T V w w'}

theorem ratioField_eq_adjoin₂_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) : T.KY V = IntermediateField.adjoin (Qb p) (e3_S_atEveryPrime T.toPre0AtEveryPrime V) := by
  unfold Pre0AtEveryPrime.KY
  congr 1
  ext z
  constructor
  · rintro ⟨g, ⟨w, hw, hg⟩, g', ⟨w', hw', hg'⟩, rfl⟩
    exact ⟨w, hw, w', hw', by rw [characterFormRatioAtEveryPrime, characterForm_eq_of_isForm_atEveryPrime hGal hOm T hV hw hg, characterForm_eq_of_isForm_atEveryPrime hGal hOm T hV hw' hg']⟩
  · rintro ⟨w, hw, w', hw', rfl⟩
    exact ⟨_, ⟨w, hw, isForm_characterForm_atEveryPrime hGal hOm T hV hw⟩, _, ⟨w', hw', isForm_characterForm_atEveryPrime hGal hOm T hV hw'⟩, rfl⟩

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3



namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 MvPolynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

def e3_I_atEveryPrime (T : Pre0AtEveryPrime A) : Type := {i : Subgroup X.F × (X.F → ℂ_[p]) × (X.F → ℂ_[p]) //
  IsOpen (i.1 : Set X.F) ∧ i.2.1 ∈ SurfaceWeightOneHomsAtEveryPrime A i.1 ∧ i.2.2 ∈ SurfaceWeightOneHomsAtEveryPrime A i.1 ∧ characterFormAtEveryPrime T i.1 i.2.2 ≠ 0}

def e3_ι_atEveryPrime (T T' : Pre0AtEveryPrime A) (i : e3_I_atEveryPrime T) : T'.KK := characterFormRatioAtEveryPrime T' i.1.1 i.1.2.1 i.1.2.2

theorem e3_zero_iff_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T T' : PreAtEveryPrime A) {W : Subgroup X.F}
    (hW : IsOpen (W : Set X.F)) (hS : T.SameRatioCurve T'.toPre0AtEveryPrime W) {u : X.F → ℂ_[p]} (hu : u ∈ SurfaceWeightOneHomsAtEveryPrime A W) :
    characterFormAtEveryPrime T.toPre0AtEveryPrime W u = 0 ↔ characterFormAtEveryPrime T'.toPre0AtEveryPrime W u = 0 := by
  have h := hS 1 ![u] ![characterFormAtEveryPrime T.toPre0AtEveryPrime W u] ![characterFormAtEveryPrime T'.toPre0AtEveryPrime W u]
    (fun j => by
      fin_cases j
      exact ⟨hu, isForm_characterForm_atEveryPrime hGal hOm T hW hu, isForm_characterForm_atEveryPrime hGal hOm T' hW hu⟩) 1 (MvPolynomial.X 0) (isHomogeneous_X _ _)
  simpa using h

theorem e3_rel_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T T' : PreAtEveryPrime A)
    (hgood : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧ T.SameRatioCurve T'.toPre0AtEveryPrime W)
    (P : MvPolynomial (e3_I_atEveryPrime T.toPre0AtEveryPrime) (Qb p)) :
    aeval (e3_ι_atEveryPrime T.toPre0AtEveryPrime T.toPre0AtEveryPrime) P = 0 ↔ aeval (e3_ι_atEveryPrime T.toPre0AtEveryPrime T'.toPre0AtEveryPrime) P = 0 := by
  obtain ⟨n, f, _, P0, rfl⟩ := exists_fin_rename P
  rw [aeval_rename, aeval_rename]
  set N : Subgroup X.F := ⨅ j, (f j).1.1 with hNdef
  have hN : IsOpen (N : Set X.F) := by
    rw [hNdef, Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun j => (f j).2.1
  obtain ⟨W, hW, hWN, hS⟩ := hgood N hN
  have hWj : ∀ j, W ≤ (f j).1.1 := fun j => le_trans hWN (iInf_le _ j)
  set u : Fin n → X.F → ℂ_[p] := fun j => (f j).1.2.1
  set u' : Fin n → X.F → ℂ_[p] := fun j => (f j).1.2.2
  have hu : ∀ j, u j ∈ SurfaceWeightOneHomsAtEveryPrime A W := fun j => (e3_res_atEveryPrime hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.1).1
  have hu' : ∀ j, u' j ∈ SurfaceWeightOneHomsAtEveryPrime A W := fun j => (e3_res_atEveryPrime hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).1
  set a : Fin n → T.KK := fun j => characterFormAtEveryPrime T.toPre0AtEveryPrime W (u j)
  set b : Fin n → T.KK := fun j => characterFormAtEveryPrime T.toPre0AtEveryPrime W (u' j)
  set a' : Fin n → T'.KK := fun j => characterFormAtEveryPrime T'.toPre0AtEveryPrime W (u j)
  set b' : Fin n → T'.KK := fun j => characterFormAtEveryPrime T'.toPre0AtEveryPrime W (u' j)
  have hb : ∀ j, b j ≠ 0 := fun j => by
    show characterFormAtEveryPrime T.toPre0AtEveryPrime W (u' j) ≠ 0
    rw [(e3_res_atEveryPrime hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).2]; exact (f j).2.2.2.2
  have hb' : ∀ j, b' j ≠ 0 := fun j => fun h => hb j ((e3_zero_iff_atEveryPrime hGal hOm T T' hW hS (hu' j)).2 h)
  have e1 : e3_ι_atEveryPrime T.toPre0AtEveryPrime T.toPre0AtEveryPrime ∘ f = fun j => a j / b j := by
    funext j
    simp only [Function.comp_apply, e3_ι_atEveryPrime, characterFormRatioAtEveryPrime, a, b, u, u']
    rw [(e3_res_atEveryPrime hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.1).2,
      (e3_res_atEveryPrime hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).2]
  have e2 : e3_ι_atEveryPrime T.toPre0AtEveryPrime T'.toPre0AtEveryPrime ∘ f = fun j => a' j / b' j := by
    funext j
    simp only [Function.comp_apply, e3_ι_atEveryPrime, characterFormRatioAtEveryPrime, a', b', u, u']
    have h1 : (f j).1.2.1 ∈ SurfaceWeightOneHomsAtEveryPrime A (f j).1.1 := (f j).2.2.1
    have h2 : (f j).1.2.2 ∈ SurfaceWeightOneHomsAtEveryPrime A (f j).1.1 := (f j).2.2.2.1
    rw [(e3_res_atEveryPrime hGal hOm T' (f j).2.1 hW (hWj j) h1).2, (e3_res_atEveryPrime hGal hOm T' (f j).2.1 hW (hWj j) h2).2]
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
      · exact ⟨hu j, isForm_characterForm_atEveryPrime hGal hOm T hW (hu j), isForm_characterForm_atEveryPrime hGal hOm T' hW (hu j)⟩
      · exact ⟨hu' j, isForm_characterForm_atEveryPrime hGal hOm T hW (hu' j), isForm_characterForm_atEveryPrime hGal hOm T' hW (hu' j)⟩)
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
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem semidirectGaloisElement_mul_atEveryPrime (f g : ArithSemidirectProductAtEveryPrime A) : semidirectGaloisElementAtEveryPrime (f * g) = semidirectGaloisElementAtEveryPrime f * semidirectGaloisElementAtEveryPrime g := by
  simp [semidirectGaloisElementAtEveryPrime]

theorem semidirectGaloisElement_one_atEveryPrime : semidirectGaloisElementAtEveryPrime (1 : ArithSemidirectProductAtEveryPrime A) = 1 := by
  simp [semidirectGaloisElementAtEveryPrime]

theorem e3_tr_mul_atEveryPrime (f g : ArithSemidirectProductAtEveryPrime A) (w : X.F → ℂ_[p]) : e3_tr_atEveryPrime (f * g) w = e3_tr_atEveryPrime f (e3_tr_atEveryPrime g w) := by
  funext v
  simp only [e3_tr_atEveryPrime, mul_inv_rev, conjOnKernel_mul_atEveryPrime, semidirectGaloisElement_mul_atEveryPrime, e3_chi_mul]
  rw [galois_smul_mul_padicComplex (semidirectGaloisElementAtEveryPrime f) (chi p (semidirectGaloisElementAtEveryPrime g)), e3_smul_chi, e3_smul_mul, mul_assoc]

theorem e3_tr_one_atEveryPrime (w : X.F → ℂ_[p]) : e3_tr_atEveryPrime (1 : ArithSemidirectProductAtEveryPrime A) w = w := by
  funext v
  simp only [e3_tr_atEveryPrime, inv_one, conjOnKernel_one_atEveryPrime, semidirectGaloisElement_one_atEveryPrime, e3_chi_one, one_mul, e3_smul_one]

theorem e3_tr_inv_atEveryPrime (f : ArithSemidirectProductAtEveryPrime A) (w : X.F → ℂ_[p]) : e3_tr_atEveryPrime f⁻¹ (e3_tr_atEveryPrime f w) = w := by
  rw [← e3_tr_mul_atEveryPrime, inv_mul_cancel, e3_tr_one_atEveryPrime]

theorem conjKernelSubgroup_inv_conjKernelSubgroup_atEveryPrime (f : ArithSemidirectProductAtEveryPrime A) (V : Subgroup X.F) : conjKernelSubgroupAtEveryPrime f⁻¹ (conjKernelSubgroupAtEveryPrime f V) = V := by
  rw [← conjKernelSubgroup_mul_atEveryPrime, inv_mul_cancel, conjKernelSubgroup_one_atEveryPrime]

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3



namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem e3_S_le_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) :
    e3_S_atEveryPrime T.toPre0AtEveryPrime V ⊆ IntermediateField.adjoin (Qb p) (Set.range (e3_ι_atEveryPrime T.toPre0AtEveryPrime T.toPre0AtEveryPrime)) := by
  rintro _ ⟨w, hw, w', hw', rfl⟩
  by_cases h : characterFormAtEveryPrime T.toPre0AtEveryPrime V w' = 0
  · rw [characterFormRatioAtEveryPrime, h, div_zero]; exact zero_mem _
  · exact IntermediateField.subset_adjoin _ _ ⟨⟨(V, w, w'), hV, hw, hw', h⟩, rfl⟩

theorem e3_top_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) (hT : T.Tower) :
    IntermediateField.adjoin (Qb p) (Set.range (e3_ι_atEveryPrime T.toPre0AtEveryPrime T.toPre0AtEveryPrime)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨V, hV, hz⟩ := hT z
  rw [ratioField_eq_adjoin₂_atEveryPrime hGal hOm T hV] at hz
  exact (IntermediateField.adjoin_le_iff.2 (e3_S_le_atEveryPrime hGal hOm T hV)) hz

theorem e3_theta_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T T' : PreAtEveryPrime A) (hT : T.Tower)
    (hgood : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧ T.SameRatioCurve T'.toPre0AtEveryPrime W) :
    ∃ θ : T.KK →+* T'.KK, (∀ s : Qb p, θ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK s) ∧
      ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ u ∈ SurfaceWeightOneHomsAtEveryPrime A V, ∀ u' ∈ SurfaceWeightOneHomsAtEveryPrime A V,
        θ (characterFormRatioAtEveryPrime T.toPre0AtEveryPrime V u u') = characterFormRatioAtEveryPrime T'.toPre0AtEveryPrime V u u' := by
  obtain ⟨θ, h1, h2⟩ := e3_gl (K := Qb p) (e3_ι_atEveryPrime T.toPre0AtEveryPrime T.toPre0AtEveryPrime) (e3_ι_atEveryPrime T.toPre0AtEveryPrime T'.toPre0AtEveryPrime)
    (fun P => (e3_rel_atEveryPrime hGal hOm T T' hgood P).1) (fun P => (e3_rel_atEveryPrime hGal hOm T T' hgood P).2)
    (e3_top_atEveryPrime hGal hOm T hT)
  refine ⟨θ, h1, fun V hV u hu u' hu' => ?_⟩
  by_cases h : characterFormAtEveryPrime T.toPre0AtEveryPrime V u' = 0
  · obtain ⟨W, hW, hWV, hS⟩ := hgood V hV
    have r1 := e3_res_atEveryPrime hGal hOm T hV hW hWV hu'
    have r2 := e3_res_atEveryPrime hGal hOm T' hV hW hWV hu'
    have h' : characterFormAtEveryPrime T'.toPre0AtEveryPrime V u' = 0 := by
      rw [← r2.2]; exact (e3_zero_iff_atEveryPrime hGal hOm T T' hW hS r1.1).1 (by rw [r1.2]; exact h)
    rw [characterFormRatioAtEveryPrime, characterFormRatioAtEveryPrime, h, h', div_zero, div_zero, map_zero]
  · exact h2 ⟨(V, u, u'), hV, hu, hu', h⟩

theorem isOpen_conj_and_conj_form_mem_atEveryPrime (hConj : ConjugationStatementAtEveryPrime p) (T : PreAtEveryPrime A) (f : ArithSemidirectProductAtEveryPrime A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHomsAtEveryPrime A V) :
    IsOpen (conjKernelSubgroupAtEveryPrime f V : Set X.F) ∧ e3_tr_atEveryPrime f w ∈ SurfaceWeightOneHomsAtEveryPrime A (conjKernelSubgroupAtEveryPrime f V) := by
  obtain ⟨T', φ, -, -, -, -, hφOm, -, -⟩ := hConj X A T f
  have h := hφOm V (conjKernelSubgroupAtEveryPrime f V) w (e3_tr_atEveryPrime f w) hV (fun v v' hv => e3_tr_cond_atEveryPrime f V w v v' hv)
  exact ⟨h.1, h.2.1.2 hw⟩

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3



namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem e3_uniq_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) (hT : T.Tower) (ψ1 ψ2 : T.KK →+* T.KK)
    (h0 : ∀ s : Qb p, ψ1 (algebraMap (Qb p) T.KK s) = ψ2 (algebraMap (Qb p) T.KK s))
    (h1 : ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ w ∈ SurfaceWeightOneHomsAtEveryPrime A V, ∀ w' ∈ SurfaceWeightOneHomsAtEveryPrime A V,
      ψ1 (characterFormRatioAtEveryPrime T.toPre0AtEveryPrime V w w') = ψ2 (characterFormRatioAtEveryPrime T.toPre0AtEveryPrime V w w')) : ψ1 = ψ2 := by
  let S : IntermediateField (Qb p) T.KK := Subfield.toIntermediateField (RingHom.eqLocusField ψ1 ψ2) h0
  have hS : IntermediateField.adjoin (Qb p) (Set.range (e3_ι_atEveryPrime T.toPre0AtEveryPrime T.toPre0AtEveryPrime)) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact h1 i.1.1 i.2.1 i.1.2.1 i.2.2.1 i.1.2.2 i.2.2.2.1
  rw [e3_top_atEveryPrime hGal hOm T hT] at hS
  ext z
  exact hS IntermediateField.mem_top

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3



namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem characterForm_conjKernelSubgroup_transport_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) (e : T.E)
    (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHomsAtEveryPrime A V) (hV' : IsOpen (conjKernelSubgroupAtEveryPrime (e : ArithSemidirectProductAtEveryPrime A) V : Set X.F)) :
    characterFormAtEveryPrime T.toPre0AtEveryPrime (conjKernelSubgroupAtEveryPrime (e : ArithSemidirectProductAtEveryPrime A) V) (e3_tr_atEveryPrime (e : ArithSemidirectProductAtEveryPrime A) w) =
      T.act e (characterFormAtEveryPrime T.toPre0AtEveryPrime V w) * Dx (T.act e T.x) := by
  have := e3_fd_atEveryPrime hGal T.toPre0AtEveryPrime hV
  have h := (((hOm X A T V hV).1 w hw).2 _ (isForm_characterForm_atEveryPrime hGal hOm T hV hw)).2.2.2.2 e (conjKernelSubgroupAtEveryPrime (e : ArithSemidirectProductAtEveryPrime A) V)
    (e3_tr_atEveryPrime (e : ArithSemidirectProductAtEveryPrime A) w) Dx hDx (fun v v' hv => e3_tr_cond_atEveryPrime (e : ArithSemidirectProductAtEveryPrime A) V w v v' hv)
  exact characterForm_eq_of_isForm_atEveryPrime hGal hOm T hV' h.1 h.2

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3



namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem isSurfaceGroup_geometric_atEveryPrime (X : BaseAtEveryPrime p) : AbsoluteGrothendieck.DeterminantFactorization.IsProPSurfaceGroup₂ p X.F := ⟨X.hyp.1.2.2.1, Or.inl X.hyp.1.2.2.2.1⟩

theorem eq_one_of_pow_eq_one_surface_atEveryPrime (hGi : AbsoluteGrothendieck.DeterminantFactorization.SurfaceSubgroupFirstProperty p) (X : BaseAtEveryPrime p) {y : X.F} {k : ℕ} (hk : 0 < k) (h : y ^ k = 1) :
    y = 1 := by
  by_contra hy
  exact (hGi X.F (isSurfaceGroup_geometric_atEveryPrime X) y hy).1 k hk h

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3



namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem e3_int_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (T : Pre0AtEveryPrime A) (z : T.KK) : IsIntegral (RatFunc (Qb p)) z := by
  obtain ⟨h1, h2, -⟩ := hGal X A T ⊤ isOpen_univ
  have : Algebra.IsIntegral (RatFunc (Qb p)) (T.M ⊤) := Algebra.IsIntegral.of_finite _ _
  exact isIntegral_trans (A := T.M ⊤) z (Algebra.IsIntegral.isIntegral z)

theorem point_mem_constants_of_coordinate_mem_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (T : Pre0AtEveryPrime A) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC)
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
  obtain ⟨q, hqm, hq⟩ := e3_int_atEveryPrime hGal T z
  have hi : IsIntegral G.C' (io z) := by
    refine ⟨q.map (j.codRestrict G.C' hj), hqm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have := congrArg io hq
    rw [Polynomial.hom_eval₂, map_zero] at this
    exact this
  obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one G.C' _
    (IsAlgClosed.degree_eq_one_of_irreducible G.C' (minpoly.irreducible hi))
  rw [← ha]; exact a.2
variable {T : PreAtEveryPrime A} {ac : ArithSemidirectProductAtEveryPrime A →* RingAut T.KK} {φ : RatFunc (Qb p) →ₐ[Qb p] T.KK}

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
