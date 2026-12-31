import Functoriality.SmallRank.AutomorphicForms.UnitaryWhittaker.FlathStatements
import Functoriality.SmallRank.Adeles.UnitaryGroups.Basic
import Functoriality.SmallRank.AutomorphicForms.GenuineSections.LatticeCoverIntegrals
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.MinkowskiPairingBruhat
import Functoriality.SmallRank.LFunctions.UnitaryUnfolding.FourierExpansionStatement
import Functoriality.SmallRank.Adeles.ThetaSums.MellinTransforms
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryUnfolding
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ aT mem_adelicMaximalCompact_iff)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
def blk {A : Type} [CommRing A] : GL ι A →* GL (ι ⊕ Unit) A where
  toFun g := ⟨fromBlocks g.val 0 0 1, fromBlocks (g⁻¹).val 0 0 1, by simp [fromBlocks_multiply],
    by simp [fromBlocks_multiply]⟩
  map_one' := Units.ext (by simp)
  map_mul' a b := Units.ext (by simp [fromBlocks_multiply])
theorem blk_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (g : GL ι A) :
    GeneralLinearGroup.map f (blk g) = blk (GeneralLinearGroup.map f g) := Units.ext (by
  show (fromBlocks g.val 0 0 1).map f = fromBlocks (g.val.map f) 0 0 1
  rw [fromBlocks_map]; simp)
theorem blk_mem_UG {𝕜 : Type} [RCLike 𝕜] {g : GL ι 𝕜} (h : g ∈ LocalHarmonicAnalysis.FlathNumberField.UG 𝕜 ι) : blk g ∈ LocalHarmonicAnalysis.FlathNumberField.UG 𝕜 (ι ⊕ Unit) := by
  show fromBlocks g.val 0 0 1 * (fromBlocks g.val 0 0 1)ᴴ = 1
  have h' : g.val * g.valᴴ = 1 := h
  simp [fromBlocks_conjTranspose, fromBlocks_multiply, h']
theorem intM_fromBlocks_one {v : AdelicSymplecticBasics.Pl E} {M : Matrix ι ι (AdelicSymplecticBasics.Fv E v)} (h : IsIntegralMatrix₃ v M) :
    IsIntegralMatrix₃ v (fromBlocks M 0 0 (1 : Matrix Unit Unit (AdelicSymplecticBasics.Fv E v))) := by
  rintro (i | i) (j | j)
  · simpa using h i j
  · simp
  · simp
  · obtain rfl := Subsingleton.elim i j; simp
theorem blk_integralGLSubgroup {v : AdelicSymplecticBasics.Pl E} {g : GL ι (AdelicSymplecticBasics.Fv E v)} (h : g ∈ SymplecticTransfer.IntegralGLSubgroup v ι) : blk g ∈ SymplecticTransfer.IntegralGLSubgroup v (ι ⊕ Unit) := by
  have : SymplecticTransfer.IntegralGLSubgroup v ι ≤ (SymplecticTransfer.IntegralGLSubgroup v (ι ⊕ Unit)).comap blk := by
    refine (Subgroup.closure_le _).2 fun x hx => Subgroup.subset_closure ⟨intM_fromBlocks_one hx.1, intM_fromBlocks_one hx.2⟩
  exact this h
theorem blk_mem_KK {k : GL ι (AdeleRingProduct E)} (h : k ∈ AdelicMaximalCompact₂ E ι) : blk k ∈ AdelicMaximalCompact₂ E (ι ⊕ Unit) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_adelicMaximalCompact_iff.1 h
  refine mem_adelicMaximalCompact_iff.2 ⟨⟨fun w => ?_, fun w => ?_⟩, fun v => ?_⟩
  · rw [blk_map]; exact blk_mem_UG (h1 w)
  · rw [blk_map]; exact blk_mem_UG (h2 w)
  · rw [blk_map]; exact blk_integralGLSubgroup (h3 v)
theorem emb_val (h : EvenUnitaryGroup n (AdeleRingProduct E)) : (emb h).1 = blk h.1 := Units.ext rfl
theorem emb_mem_unitaryAdelicMaximalCompact {k : EvenUnitaryGroup n (AdeleRingProduct E)} (hk : k ∈ UnitaryAdelicMaximalCompact (EvenFormMatrix n (AdeleRingProduct E))) : emb k ∈ UnitaryAdelicMaximalCompact (OddFormMatrix n (AdeleRingProduct E)) := by
  rw [mem_unitaryAdelicMaximalCompact_iff] at hk ⊢; rw [emb_val]; exact blk_mem_KK hk
theorem emb_ΓU {γ : EvenUnitaryGroup n (AdeleRingProduct E)} (hγ : γ ∈ ΓU (EvenFormMatrix n (AdeleRingProduct E))) : emb γ ∈ ΓU (OddFormMatrix n (AdeleRingProduct E)) := by
  obtain ⟨γ0, e⟩ := mem_ΓU.1 hγ
  exact mem_ΓU.2 ⟨blk γ0, by rw [blk_map, e, emb_val]⟩
theorem emb_Up {ω : EvenUnitaryGroup n (AdeleRingProduct E)} (h : Up (wtB n) ω) : Up (wG (wtB n)) (emb ω) := by
  rintro (a | a) (b | b) hab
  · exact h a b hab
  · rfl
  · rfl
  · exact absurd hab (lt_irrefl _)
theorem isΩ_emb {Ω : Set (EvenUnitaryGroup n (AdeleRingProduct E))} (h : (unitaryDatumH E n).IsΩ Ω) : (unitaryDatumG E n).IsΩ (emb '' Ω) :=
  ⟨h.1.image emb_cont, by rintro _ ⟨ω, hω, rfl⟩; exact emb_Up (h.2 ω hω)⟩
end UnitaryWhittaker.UnitaryUnfolding
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace Cv
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV eR AdelicMaximalCompact₂)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem mem_archimedeanPartUnitaryNN₃ {h : AdelicUnitaryNN E n} : h ∈ ArchimedeanPartUnitaryNN E n ↔ ∀ i j, (UnitaryLift.mat h i j).2 = (1 : Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) i j := by
  have key : h ∈ ArchimedeanPartUnitaryNN E n ↔ ∀ v : V E, pV v (emb h) = 1 := by
    simp [ArchimedeanPartUnitaryNN, ArchimedeanUnitarySubgroup, Subgroup.mem_comap, Subgroup.mem_iInf, MonoidHom.mem_ker]
  rw [key]
  constructor
  · intro H i j
    refine AutomorphicRepresentationsGL.ext_ev fun w => ?_
    have := congrArg (fun g : LocalOddUnitary n (orb w) => (g.1.val) (.inl i) (.inl j) (atO w)) (H (orb w))
    have e : ∀ x : AdeleRingProduct E, prA (orb w) x (atO w) = AutomorphicRepresentationsGL.ev w x.2 := fun x => rfl
    simp only [pV, oddUnitaryMap, unitaryGroupMap, emb, mkU] at this
    change prA (orb w) (UnitaryLift.mat h i j) (atO w) = (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion (orb w))) (.inl i) (.inl j) (atO w) at this
    rw [e, one_apply] at this
    rw [one_apply]
    by_cases h1 : i = j
    · subst h1; simp only [if_true] at this ⊢; rw [this, map_one]; rfl
    · simp only [h1, Sum.inl.injEq, if_false] at this ⊢; rw [this, map_zero]; rfl
  · intro H v
    refine Subtype.ext (Units.ext (Matrix.ext fun a b => funext fun w => ?_))
    show prA v ((emb h).1.val a b) w = (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)) a b w
    have e : ∀ x : AdeleRingProduct E, prA v x w = AutomorphicRepresentationsGL.ev w.1 x.2 := fun x => rfl
    rw [e]
    rcases a with a | a <;> rcases b with b | b
    · have : (emb h).1.val (.inl a) (.inl b) = UnitaryLift.mat h a b := rfl
      rw [this, H a b, one_apply, one_apply]
      split_ifs with h1 h2 h2 <;> simp_all <;> rfl
    all_goals simp [emb, mkU, one_apply] <;> rfl

theorem isClosed_Hinf : IsClosed (ArchimedeanPartUnitaryNN E n : Set (AdelicUnitaryNN E n)) := by
  have : (ArchimedeanPartUnitaryNN E n : Set (AdelicUnitaryNN E n)) =
      ⋂ i, ⋂ j, {h | (UnitaryLift.mat h i j).2 = (1 : Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) i j} := by
    ext h; simp only [SetLike.mem_coe, mem_archimedeanPartUnitaryNN₃, Set.mem_iInter, Set.mem_setOf_eq]
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq
    (continuous_snd.comp ((continuous_apply j).comp ((continuous_apply i).comp mat_cont))) continuous_const
instance : LocallyCompactSpace (ArchimedeanPartUnitaryNN E n) := locallyCompactSpace_closed_subgroup isClosed_Hinf
theorem isClosed_NI : IsClosed (ArchimedeanUnipotentNN E n : Set (ArchimedeanPartUnitaryNN E n)) :=
  (isClosed_unipotentRadical (S := EvenFormMatrix n (AdeleRingProduct E)) (wtB n)).preimage continuous_subtype_val
instance : LocallyCompactSpace (ArchimedeanUnipotentNN E n) := locallyCompactSpace_closed_subgroup isClosed_NI
section pM
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def pM (M : Matrix ι ι (AdeleRingProduct E)) : Matrix ι ι (AdeleRingProduct E) := Matrix.of fun i j => ((M i j).1, (1 : Matrix ι ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) i j)
end pM
end Cv
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace Cv
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV eR AdelicMaximalCompact₂)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def eK (t : AutomorphicRepresentationsGL.CP E → ℂ) : AdeleRingProduct E := ((fun _ => 1, t), 1)
theorem complexPlacesAdele_mul (t t' : AutomorphicRepresentationsGL.CP E → ℂ) : eK (t * t') = eK t * eK t' :=
  Prod.ext (Prod.ext (funext fun _ => (mul_one 1).symm) rfl) (mul_one 1).symm
theorem eK_map_one : eK (1 : AutomorphicRepresentationsGL.CP E → ℂ) = 1 := rfl
def eU (t : AutomorphicRepresentationsGL.CP E → ℂ) (h : ∀ w, t w ≠ 0) : (AdeleRingProduct E)ˣ :=
  ⟨eK t, eK t⁻¹, by rw [← complexPlacesAdele_mul]; convert eK_map_one (E := E); funext w; exact mul_inv_cancel₀ (h w),
    by rw [← complexPlacesAdele_mul]; convert eK_map_one (E := E); funext w; exact inv_mul_cancel₀ (h w)⟩
def dK (t : Fin n → AutomorphicRepresentationsGL.CP E → ℂ) (h : ∀ i w, t i w ≠ 0) : GL (Fin n) (AdeleRingProduct E) := SymplecticTransfer.dg fun i => eU (t i) (h i)
def ex (s : Fin n → AutomorphicRepresentationsGL.CP E → ℝ) : Fin n → AutomorphicRepresentationsGL.CP E → ℂ := fun i w => ((Real.exp (s i w) : ℝ) : ℂ)
theorem ex_ne (s : Fin n → AutomorphicRepresentationsGL.CP E → ℝ) (i w) : ex s i w ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
def τ (s : Fin n → AutomorphicRepresentationsGL.CP E → ℝ) : AdelicUnitaryNN E n := mH (dK (ex s) (ex_ne s))
def cs (k : Fin n × AutomorphicRepresentationsGL.CP E → ℝ) : Fin n → AutomorphicRepresentationsGL.CP E → ℝ := fun i w => ∑ j ∈ Finset.Ici i, k (j, w)
def T (k : Fin n × AutomorphicRepresentationsGL.CP E → ℝ) : AdelicUnitaryNN E n := τ (cs k)
end Cv
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace Cv
open SymplecticTransfer UnitaryLift EisensteinContinuation.K
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV eR AdelicMaximalCompact₂ jG tG matL pF)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
instance cntGE : Countable (GG n E) := by
  have : Countable (GL (OddUnitaryIndex n) E) := AutomorphicRepresentationsGL.glCount
  infer_instance
instance cntΓ : Countable (ΓG E n) := by
  have : Countable (Set.range (rationalPointsToAdelic₂ : GG n E →* AdelicOddUnitary E n)) := (Set.countable_range _).to_subtype
  exact this
end Cv
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.Four
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG)
section gen
variable {A : Type} [CommRing A] [StarRing A] {n : ℕ}
theorem mat_heisenbergElement (x : Fin n → A) (b : Matrix (Fin n) (Fin n) A) (h) : UnitaryLift.mat (uG x b h) =
    (fromBlocks (fromBlocks 1 b 0 1) (fromRows (replicateCol Unit (-star x)) 0)
    (fromCols (0 : Matrix Unit (Fin n) A) (replicateRow Unit x)) 1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A) := rfl
theorem oddUnipotent_congr {x x' : Fin n → A} {b b' : Matrix (Fin n) (Fin n) A} {h h'} (e : x = x') (e' : b = b') :
    uG x b h = uG x' b' h' := by
  subst e e'; rfl
theorem heisenbergElement_mul₂ (x x' : Fin n → A) (b b' : Matrix (Fin n) (Fin n) A) (h h' h2) :
    uG x b h * uG x' b' h' = uG (x + x') (b + b' - vecMulVec (star x) x') h2 := by
  refine Subtype.ext (Units.ext ?_)
  show UnitaryLift.mat (uG x b h) * UnitaryLift.mat (uG x' b' h') = UnitaryLift.mat (uG (x + x') (b + b' - vecMulVec (star x) x') h2)
  simp only [mat_heisenbergElement]
  ext ((i | i) | i) ((j | j) | j) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, one_apply, vecMulVec_apply, add_comm, sub_eq_add_neg]
theorem emb_nH_mul_uG (c : Skew n A) (x : Fin n → A) (b : Matrix (Fin n) (Fin n) A) (h h2) :
    emb (UnitaryLift.nH c) * uG x b h = uG x (b + c.1) h2 := by
  refine Subtype.ext (Units.ext ?_)
  show fromBlocks (fromBlocks 1 c.1 0 1) 0 0 1 * UnitaryLift.mat (uG x b h) = UnitaryLift.mat (uG x (b + c.1) h2)
  simp only [mat_heisenbergElement]
  ext ((i | i) | i) ((j | j) | j) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, one_apply, add_comm]
theorem oddUnipotent_mul_emb_evenUnipotent_eq_add (c : Skew n A) (x : Fin n → A) (b : Matrix (Fin n) (Fin n) A) (h h2) :
    uG x b h * emb (UnitaryLift.nH c) = uG x (b + c.1) h2 := by
  refine Subtype.ext (Units.ext ?_)
  show UnitaryLift.mat (uG x b h) * fromBlocks (fromBlocks 1 c.1 0 1) 0 0 1 = UnitaryLift.mat (uG x (b + c.1) h2)
  simp only [mat_heisenbergElement]
  ext ((i | i) | i) ((j | j) | j) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, one_apply, add_comm]
variable [Invertible (2 : A)]
theorem star_half : star (⅟(2 : A)) = ⅟2 := by
  have := congrArg star (invOf_mul_self (2 : A))
  rw [star_mul', star_one, star_ofNat] at this
  exact (invOf_eq_left_inv this).symm
def cz (x y : Fin n → A) : Skew n A := ⟨⅟(2 : A) • (vecMulVec (star y) x - vecMulVec (star x) y), by
  rw [skewAdjoint.mem_iff]
  ext i j
  simp only [star_eq_conjTranspose, conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply,
    Pi.star_apply, smul_eq_mul, star_mul', star_sub, star_star, star_half, Matrix.neg_apply]
  ring⟩
def bX (x : Fin n → A) : Matrix (Fin n) (Fin n) A := -(⅟(2 : A) • vecMulVec (star x) x)
theorem bX_add_conjTranspose (x : Fin n → A) : bX x + (bX x)ᴴ = -vecMulVec (star x) x := by
  have h2 := invOf_two_add_invOf_two (R := A)
  ext i j
  simp only [bX, Matrix.add_apply, conjTranspose_apply, Matrix.neg_apply, vecMulVec_apply, Pi.star_apply,
    Matrix.smul_apply, smul_eq_mul, star_neg, star_mul', star_star, star_half]
  linear_combination (-(star (x i) * x j)) * h2
theorem add_skew {b r : Matrix (Fin n) (Fin n) A} (h : b + bᴴ = r) (c : Skew n A) : b + c.1 + (b + c.1)ᴴ = r := by
  have hc : (c.1)ᴴ = -c.1 := c.2
  rw [conjTranspose_add, hc, ← h]; abel
theorem uX_eq_uG (x : Fin n → A) : uX x = uG x (bX x) (bX_add_conjTranspose x) := rfl
theorem heisenbergSection_mul (x y : Fin n → A) : uX x * uX y = emb (UnitaryLift.nH (cz x y)) * uX (x + y) := by
  have h2 := invOf_two_add_invOf_two (R := A)
  have e : (-(⅟(2 : A) • vecMulVec (star x) x) + -(⅟(2 : A) • vecMulVec (star y) y) - vecMulVec (star x) y) =
      -(⅟(2 : A) • vecMulVec (star (x + y)) (x + y)) + (cz x y).1 := by
    ext i j
    simp only [cz, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
      Pi.add_apply, smul_eq_mul, star_add]
    linear_combination (star (x i) * y j) * h2
  have hb := add_skew (bX_add_conjTranspose (x + y)) (cz x y)
  rw [uX_eq_uG, uX_eq_uG, uX_eq_uG, heisenbergElement_mul₂ _ _ _ _ _ _ (by rw [show bX x + bX y - vecMulVec (star x) y = bX (x + y) + (cz x y).1 from e]; exact hb),
    emb_nH_mul_uG _ _ _ _ hb]
  exact oddUnipotent_congr rfl e
theorem heisenbergSection_zero : uX (0 : Fin n → A) = 1 := by
  refine Subtype.ext (Units.ext ?_)
  show UnitaryLift.mat (uG 0 (bX (0 : Fin n → A)) (bX_add_conjTranspose 0)) = 1
  rw [mat_heisenbergElement]
  ext ((i | i) | i) ((j | j) | j) <;> simp [one_apply, bX]
theorem emb_nH_mul_uX_comm (c : Skew n A) (x : Fin n → A) : emb (UnitaryLift.nH c) * uX x = uX x * emb (UnitaryLift.nH c) := by
  rw [uX_eq_uG, emb_nH_mul_uG _ _ _ _ (add_skew (bX_add_conjTranspose x) c), oddUnipotent_mul_emb_evenUnipotent_eq_add _ _ _ _ (add_skew (bX_add_conjTranspose x) c)]
theorem nH_mul_nH (c d : Skew n A) : UnitaryLift.nH c * UnitaryLift.nH d = UnitaryLift.nH (c + d) := by
  refine Subtype.ext (Units.ext ?_)
  show fromBlocks 1 c.1 0 1 * fromBlocks 1 d.1 0 1 = fromBlocks 1 (c + d).1 0 1
  simp [fromBlocks_multiply, add_comm]
theorem comm_nH' (c d : Skew n A) : UnitaryLift.nH c * UnitaryLift.nH d = UnitaryLift.nH d * UnitaryLift.nH c := by
  rw [nH_mul_nH, nH_mul_nH, add_comm]
theorem vectorUnipotent_vecMul_mul_emb_evenLevi (s : Fin n → A) (a : GL (Fin n) A) : uX (s ᵥ* a.valᴴ) * emb (mH a) = emb (mH a) * uX s := by
  have h1 : a.valᴴ * (a⁻¹).valᴴ = 1 := by rw [← conjTranspose_mul, Units.inv_mul, conjTranspose_one]
  have h2 : (s ᵥ* a.valᴴ) ᵥ* (a⁻¹).valᴴ = s := by rw [vecMul_vecMul, h1, vecMul_one]
  have h3 : star (s ᵥ* a.valᴴ) = a.val *ᵥ star s := by
    rw [star_vecMul, conjTranspose_conjTranspose]
  have h4 : bX (s ᵥ* a.valᴴ) * (a⁻¹).valᴴ = a.val * bX s := by
    simp only [bX, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, h3]
    congr 2
    rw [vecMulVec_eq Unit, vecMulVec_eq Unit, Matrix.mul_assoc, ← replicateRow_vecMul, h2, replicateCol_mulVec, Matrix.mul_assoc]
  refine Subtype.ext (Units.ext ?_)
  show UnitaryLift.mat (uX (s ᵥ* a.valᴴ)) * fromBlocks (fromBlocks a.val 0 0 (a⁻¹).valᴴ) 0 0 1 =
    fromBlocks (fromBlocks a.val 0 0 (a⁻¹).valᴴ) 0 0 1 * UnitaryLift.mat (uX s)
  rw [uX_eq_uG, uX_eq_uG, mat_heisenbergElement, mat_heisenbergElement]
  ext ((i | i) | i) ((j | j) | j) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, one_apply]
  · rw [← Matrix.coe_units_inv]; exact congrFun (congrFun h4 i) j
  · exact congrFun h3 i
  · rw [← Matrix.coe_units_inv]; exact congrFun h2 j
end gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem exists_eq_emb_evenUnipotent_mul_vectorUnipotent {u : GG n (AdeleRingProduct E)} (hu : u ∈ UQ n n (AdeleRingProduct E)) : ∃ (c : Skew n (AdeleRingProduct E)) (t : Fin n → AdeleRingProduct E), u = emb (UnitaryLift.nH c) * uX t := by
  have hR := mem_unipotentRadical_iff.1 hu
  have e : ∀ i : Fin n, (if (i : ℕ) < n then (1 : ℤ) else 0) = 1 := fun i => if_pos i.2
  have e' : ∀ i : Fin n, (if (i : ℕ) < n then (-1 : ℤ) else 0) = -1 := fun i => if_pos i.2
  set M := UnitaryLift.mat u with hM
  have m1 : ∀ i j, M (.inl (.inl i)) (.inl (.inl j)) = (1 : Matrix _ _ (AdeleRingProduct E)) i j := fun i j => by
    simpa [one_apply] using hR (.inl (.inl i)) (.inl (.inl j)) (by simp [wG, maximalParabolicWeight, e])
  have m2 : ∀ i j, M (.inl (.inr i)) (.inl (.inl j)) = 0 := fun i j => by
    simpa [one_apply] using hR (.inl (.inr i)) (.inl (.inl j)) (by simp [wG, maximalParabolicWeight, e, e'])
  have m3 : ∀ i j, M (.inl (.inr i)) (.inl (.inr j)) = (1 : Matrix _ _ (AdeleRingProduct E)) i j := fun i j => by
    simpa [one_apply] using hR (.inl (.inr i)) (.inl (.inr j)) (by simp [wG, maximalParabolicWeight, e'])
  have m4 : ∀ i j, M (.inl (.inr i)) (.inr j) = 0 := fun i j => by
    simpa [one_apply] using hR (.inl (.inr i)) (.inr j) (by simp [wG, maximalParabolicWeight, e'])
  have m5 : ∀ i j, M (.inr i) (.inl (.inl j)) = 0 := fun i j => by
    simpa [one_apply] using hR (.inr i) (.inl (.inl j)) (by simp [wG, maximalParabolicWeight, e])
  have m6 : ∀ i j, M (.inr i) (.inr j) = 1 := fun i j => by
    obtain rfl := Subsingleton.elim i j
    simpa [one_apply] using hR (.inr i) (.inr i) (by simp [wG])
  have hU : M * OddFormMatrix n (AdeleRingProduct E) * Mᴴ = OddFormMatrix n (AdeleRingProduct E) := u.2
  have u1 := fun i => congrFun (congrFun hU (.inr ())) (.inl (.inl i))
  have u2 := fun i j => congrFun (congrFun hU (.inl (.inl i))) (.inl (.inl j))
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, OddFormMatrix, EvenFormMatrix] at u1 u2
  simp [m1, m2, m3, m4, m5, m6, one_apply, apply_ite star] at u1 u2
  set x : Fin n → AdeleRingProduct E := fun j => M (.inr ()) (.inl (.inr j)) with hx
  set B : Matrix (Fin n) (Fin n) (AdeleRingProduct E) := fun i j => M (.inl (.inl i)) (.inl (.inr j)) with hB
  have c1 : ∀ i, M (.inl (.inl i)) (.inr ()) = -star (x i) := fun i => by
    have := congrArg star (u1 i)
    simp only [star_add, star_star, star_zero] at this
    exact eq_neg_of_add_eq_zero_right this
  have h : B + Bᴴ = -vecMulVec (star x) x := by
    refine Matrix.ext fun i j => ?_
    have := u2 i j
    simp only [c1, star_neg, star_star, neg_mul, mul_neg, neg_neg] at this
    simp only [Matrix.add_apply, conjTranspose_apply, Matrix.neg_apply, vecMulVec_apply, Pi.star_apply]
    exact eq_neg_of_add_eq_zero_left this
  have hc : B - bX x ∈ skewAdjoint (Matrix (Fin n) (Fin n) (AdeleRingProduct E)) := by
    rw [skewAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_sub]
    have := bX_add_conjTranspose x
    rw [eq_neg_add_of_add_eq h, eq_neg_add_of_add_eq this]; abel
  refine ⟨⟨_, hc⟩, x, ?_⟩
  have hb := add_skew (bX_add_conjTranspose x) ⟨_, hc⟩
  rw [uX_eq_uG, emb_nH_mul_uG _ _ _ _ hb]
  refine Subtype.ext (Units.ext ?_)
  show M = UnitaryLift.mat (uG x _ hb)
  rw [mat_heisenbergElement]
  refine Matrix.ext ?_
  rintro ((i | i) | i) ((j | j) | j)
  · simpa using m1 i j
  · have : (bX x + (B - bX x)) i j = B i j := by rw [add_sub_cancel]
    exact this.symm
  · simp [c1]
  · simpa using m2 i j
  · simpa using m3 i j
  · simpa using m4 i j
  · simpa using m5 i j
  · simp [hx]
  · simpa using m6 i j
theorem continuous_uX : Continuous (uX : (Fin n → AdeleRingProduct E) → AdelicOddUnitary E n) := by
  refine continuous_unitaryGroup_of_continuous_mat SG_mul_self₂ ?_
  show Continuous fun t : Fin n → AdeleRingProduct E => UnitaryLift.mat (uG t (bX t) (bX_add_conjTranspose t))
  simp only [mat_heisenbergElement]
  refine continuous_matrix ?_
  rintro ((i | i) | i) ((j | j) | j) <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, fromRows_apply_inl,
      fromRows_apply_inr, fromCols_apply_inl, fromCols_apply_inr, replicateCol_apply, replicateRow_apply, bX,
      Matrix.neg_apply, Matrix.smul_apply, vecMulVec_apply, Pi.neg_apply, Pi.star_apply, Matrix.zero_apply, smul_eq_mul] <;>
    fun_prop
theorem vectorUnipotent_rational_mem_rationalPoints (q : Fin n → E) : uX (RankinSelbergTheory.rv q) ∈ ΓG E n := by
  let _ : Invertible (2 : E) := invertibleOfNonzero two_ne_zero
  have h2 : φK E 2⁻¹ = ⅟(2 : AdeleRingProduct E) :=
    (invOf_eq_right_inv (by rw [← map_ofNat (φK E) 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one])).symm
  refine ⟨uX q, Subtype.ext (Units.ext ?_)⟩
  show (UnitaryLift.mat (uG q (bX q) (bX_add_conjTranspose q))).map (φK E) = UnitaryLift.mat (uG (RankinSelbergTheory.rv q) (bX (RankinSelbergTheory.rv q)) (bX_add_conjTranspose _))
  rw [mat_heisenbergElement, mat_heisenbergElement]
  refine Matrix.ext ?_
  rintro ((i | i) | i) ((j | j) | j) <;>
    simp [bX, vecMulVec_apply, one_apply, RankinSelbergTheory.rv, φK_star, h2, apply_ite (φK E)]
end UnitaryWhittaker.Four
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.Four
open SymplecticTransfer UnitaryLift UnitaryWhittaker.UnitaryUnfolding
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (ch IsNondegenerateAdeleCharacter)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {χ : AddChar (AdeleRingProduct E) ℂ}
  {FX : Set (Fin n → AdeleRingProduct E)}
abbrev AdelicVector₂ (E : Type) [Field E] [NumberField E] (n : ℕ) := Fin n → AdeleRingProduct E
def IsRationallyPeriodic (f : AdelicVector₂ E n → ℂ) : Prop := ∀ q : Fin n → E, ∀ t, f (t + RankinSelbergTheory.rv q) = f t
def cf (χ : AddChar (AdeleRingProduct E) ℂ) (FX : Set (AdelicVector₂ E n)) (f : AdelicVector₂ E n → ℂ) (y : Fin n → E) : ℂ :=
  ∫ t in FX, f t * conj (ch χ y t) ∂(RankinSelbergTheory.μV E (Fin n))
theorem isRationallyPeriodic_ch (h : IsNondegenerateAdeleCharacter χ) (y q : Fin n → E) : IsRationallyPeriodic (ch χ y) := fun q t => by
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.dualCharacter_add_right]
  have := h.dualCharacter_rational y q
  rw [show RankinSelbergTheory.rv q = fun i => φK E (q i) from rfl, this, mul_one]
theorem IsRationallyPeriodic.mul {f g : AdelicVector₂ E n → ℂ} (hf : IsRationallyPeriodic f) (hg : IsRationallyPeriodic g) : IsRationallyPeriodic fun t => f t * g t := fun q t => by beta_reduce; rw [hf, hg]
theorem IsRationallyPeriodic.conj {f : AdelicVector₂ E n → ℂ} (hf : IsRationallyPeriodic f) : IsRationallyPeriodic fun t => conj (f t) := fun q t => by beta_reduce; rw [hf]
theorem IsRationallyPeriodic.sub {f g : AdelicVector₂ E n → ℂ} (hf : IsRationallyPeriodic f) (hg : IsRationallyPeriodic g) : IsRationallyPeriodic fun t => f t - g t := fun q t => by beta_reduce; rw [hf, hg]
theorem IsRationallyPeriodic.vadd {f : AdelicVector₂ E n → ℂ} (hf : IsRationallyPeriodic f) (g : rationalVectorLattice E n) (x : AdelicVector₂ E n) : f (g +ᵥ x) = f x := by
  obtain ⟨_, q, rfl⟩ := g
  show f (RankinSelbergTheory.rv q + x) = f x
  rw [add_comm, hf]
instance : Countable (rationalVectorLattice E n) := by
  have : Function.Surjective (fun q : Fin n → E => (⟨RankinSelbergTheory.rv q, q, rfl⟩ : rationalVectorLattice E n)) := fun ⟨_, q, rfl⟩ => ⟨q, rfl⟩
  exact this.countable
theorem fd_shift (hF : IsAddFundamentalDomain (rationalVectorLattice E n) FX (RankinSelbergTheory.μV E (Fin n))) (s : AdelicVector₂ E n) :
    IsAddFundamentalDomain (rationalVectorLattice E n) ((· + -s) ⁻¹' FX) (RankinSelbergTheory.μV E (Fin n)) := by
  have := hF.vadd_of_comm (G' := AdelicVector₂ E n) s
  have e : (· + -s) ⁻¹' FX = s +ᵥ FX := by
    refine Set.ext fun x => ?_
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    simp [add_comm]
  rw [e]; exact this
theorem int_shift (hF : IsAddFundamentalDomain (rationalVectorLattice E n) FX (RankinSelbergTheory.μV E (Fin n))) {f : AdelicVector₂ E n → ℂ} (hf : IsRationallyPeriodic f) (s : AdelicVector₂ E n) :
    ∫ t in FX, f (t + s) ∂(RankinSelbergTheory.μV E (Fin n)) = ∫ t in FX, f t ∂(RankinSelbergTheory.μV E (Fin n)) := by
  have e : (· + s) ⁻¹' ((· + -s) ⁻¹' FX) = FX := by ext x; simp
  have := (measurePreserving_add_right (RankinSelbergTheory.μV E (Fin n)) s).setIntegral_preimage_emb
    (measurableEmbedding_addRight s) f ((· + -s) ⁻¹' FX)
  rw [e] at this
  rw [this]
  exact (fd_shift hF s).setIntegral_eq hF hf.vadd
theorem cf_comp_add_right (h : IsNondegenerateAdeleCharacter χ) (hF : IsAddFundamentalDomain (rationalVectorLattice E n) FX (RankinSelbergTheory.μV E (Fin n))) {f : AdelicVector₂ E n → ℂ} (hf : IsRationallyPeriodic f)
    (y : Fin n → E) (s : AdelicVector₂ E n) : cf χ FX (fun t => f (t + s)) y = ch χ y s * cf χ FX f y := by
  have e : ∀ t, f (t + s) * conj (ch χ y t) = ch χ y s * (f (t + s) * conj (ch χ y (t + s))) := fun t => by
    rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.dualCharacter_add_right, map_mul]
    have : ch χ y s * conj (ch χ y s) = 1 := by
      rw [Complex.mul_conj', h.norm_dualCharacter]; simp
    linear_combination (-(f (t + s) * conj (ch χ y t))) * this
  simp only [cf, e, integral_const_mul]
  rw [int_shift hF (hf.mul ((isRationallyPeriodic_ch h y 0).conj)) s]
theorem exists_ch_ne_one₂ (h : IsNondegenerateAdeleCharacter χ) {ζ : Fin n → E} (hζ : ζ ≠ 0) : ∃ s, ch χ ζ s ≠ 1 := by
  by_contra! k
  refine hζ (funext fun i => (φK E).injective ((h.nd _ fun y => ?_).trans (map_zero _).symm))
  have := k (Pi.single i y)
  rwa [LocalHarmonicAnalysis.StrongMultiplicityOne₂.ch, Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp), Pi.single_eq_same,
    mul_comm] at this
open Classical in
theorem orth (h : IsNondegenerateAdeleCharacter χ) (hF : IsAddFundamentalDomain (rationalVectorLattice E n) FX (RankinSelbergTheory.μV E (Fin n))) (h1 : RankinSelbergTheory.μV E (Fin n) FX = 1)
    (ξ η : Fin n → E) : ∫ t in FX, ch χ ξ t * conj (ch χ η t) ∂(RankinSelbergTheory.μV E (Fin n)) = if ξ = η then 1 else 0 := by
  simp only [← h.dualCharacter_neg, ← LocalHarmonicAnalysis.StrongMultiplicityOne₂.dualCharacter_add_left]
  split_ifs with e
  · simp [e, LocalHarmonicAnalysis.StrongMultiplicityOne₂.dualCharacter_zero, Measure.real, h1]
  have hζ : ξ + -η ≠ 0 := fun k => e (add_neg_eq_zero.1 k)
  obtain ⟨s, hs⟩ := exists_ch_ne_one₂ h hζ
  have := int_shift hF (isRationallyPeriodic_ch h (ξ + -η) 0) s
  simp only [LocalHarmonicAnalysis.StrongMultiplicityOne₂.dualCharacter_add_right, integral_mul_const] at this
  exact by_contra fun c => hs (mul_right_cancel₀ c ((mul_comm _ _).trans this |>.trans (one_mul _).symm))
theorem eq_zero_of_fourierCoeff_eq_zero (h : IsNondegenerateAdeleCharacter χ) (hF : IsAddFundamentalDomain (rationalVectorLattice E n) FX (RankinSelbergTheory.μV E (Fin n))) (h1 : RankinSelbergTheory.μV E (Fin n) FX = 1)
    {g : AdelicVector₂ E n → ℂ} (gc : Continuous g) (gb : ∃ C, ∀ t, ‖g t‖ ≤ C) (gp : IsRationallyPeriodic g) (h0 : ∀ y, cf χ FX g y = 0) (x) : g x = 0 := by
  have : IsFiniteMeasure ((RankinSelbergTheory.μV E (Fin n)).restrict FX) := ⟨by simp [h1]⟩
  obtain ⟨C, hC⟩ := gb
  have k := h.complete ((RankinSelbergTheory.μV E (Fin n)).restrict FX) (p := id) (fun g hg => hg.aestronglyMeasurable) gc
    (fun q t => by rw [add_comm]; exact gp q t) fun ξ => by
      have := h0 (-ξ)
      simpa only [cf, h.dualCharacter_neg, Complex.conj_conj, id] using this
  simp only [id, Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal, Complex.ofReal_eq_zero] at k
  have ib : Integrable (fun t => ‖g t‖ ^ 2) ((RankinSelbergTheory.μV E (Fin n)).restrict FX) :=
    Integrable.of_bound (gc.norm.pow 2).aestronglyMeasurable (C ^ 2) (.of_forall fun t => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC t) 2)
  rw [integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) ib] at k
  have A0 : RankinSelbergTheory.μV E (Fin n) ({t | g t ≠ 0} ∩ FX) = 0 := by
    rw [← Measure.restrict_apply (isOpen_ne_fun gc continuous_const).measurableSet]
    have k' : ∀ᵐ t ∂((RankinSelbergTheory.μV E (Fin n)).restrict FX), ‖g t‖ ^ 2 = 0 := k
    refine measure_mono_null ?_ ((ae_iff (p := fun t => ‖g t‖ ^ 2 = 0)).1 k')
    intro t ht hk
    exact ht (by simpa using hk)
  have := hF.measure_zero_of_invariant {t | g t ≠ 0} (fun a => Set.ext fun t => by
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    simp only [Set.mem_ofPred_eq, gp.vadd]) A0
  have e := (IsOpen.measure_eq_zero_iff (RankinSelbergTheory.μV E (Fin n)) (isOpen_ne_fun gc continuous_const)).1 this
  by_contra c
  exact Set.notMem_empty x (e ▸ c)
theorem hasSum_cf_apply_zero (h : IsNondegenerateAdeleCharacter χ) (hF : IsAddFundamentalDomain (rationalVectorLattice E n) FX (RankinSelbergTheory.μV E (Fin n))) (h1 : RankinSelbergTheory.μV E (Fin n) FX = 1)
    {f : AdelicVector₂ E n → ℂ} (fc : Continuous f) (fb : ∃ C, ∀ t, ‖f t‖ ≤ C) (fp : IsRationallyPeriodic f)
    (hs : Summable fun y => ‖cf χ FX f y‖) : HasSum (cf χ FX f) (f 0) := by
  classical
  have : IsFiniteMeasure ((RankinSelbergTheory.μV E (Fin n)).restrict FX) := ⟨by simp [h1]⟩
  set a := cf χ FX f with ha
  have c : Continuous fun x => ∑' ξ, a ξ * ch χ ξ x :=
    continuous_tsum (fun ξ => continuous_const.mul (h.continuous_dualCharacter ξ)) hs fun ξ x => by
      rw [norm_mul, h.norm_dualCharacter, mul_one]
  have bS : ∀ x, ‖∑' ξ, a ξ * ch χ ξ x‖ ≤ ∑' ξ, ‖a ξ‖ := fun x =>
    tsum_of_norm_bounded hs.hasSum fun ξ => by rw [norm_mul, h.norm_dualCharacter, mul_one]
  have pS : IsRationallyPeriodic fun x => ∑' ξ, a ξ * ch χ ξ x := fun q t => by
    simp only [isRationallyPeriodic_ch h _ q q t]
  obtain ⟨C, hC⟩ := fb
  have ic : ∀ ξ η, Integrable (fun t => ch χ ξ t * conj (ch χ η t)) ((RankinSelbergTheory.μV E (Fin n)).restrict FX) := fun ξ η =>
    Integrable.of_bound ((h.continuous_dualCharacter ξ).mul (Complex.continuous_conj.comp (h.continuous_dualCharacter η))).aestronglyMeasurable 1
      (.of_forall fun t => by simp [h.norm_dualCharacter])
  have iS : ∀ η, ∫ t in FX, (∑' ξ, a ξ * ch χ ξ t) * conj (ch χ η t) ∂(RankinSelbergTheory.μV E (Fin n)) = a η := fun η => by
    simp only [← tsum_mul_right, mul_assoc]
    rw [← integral_tsum_of_summable_integral_norm]
    · simp only [integral_const_mul, orth h hF h1, mul_ite, mul_one, mul_zero, tsum_ite_eq]
    · exact fun ξ => (ic ξ η).const_mul _
    · refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun ξ => ?_) hs
      refine le_of_eq ?_
      simp [h.norm_dualCharacter, Measure.real, h1]
  have z := eq_zero_of_fourierCoeff_eq_zero h hF h1 (g := fun x => f x - ∑' ξ, a ξ * ch χ ξ x) (fc.sub c)
    ⟨C + ∑' ξ, ‖a ξ‖, fun t => (norm_sub_le _ _).trans (add_le_add (hC t) (bS t))⟩ (fp.sub pS) fun η => by
      have i1 : ∀ F : AdelicVector₂ E n → ℂ, Continuous F → (∃ C, ∀ t, ‖F t‖ ≤ C) →
          Integrable (fun t => F t * conj (ch χ η t)) ((RankinSelbergTheory.μV E (Fin n)).restrict FX) := fun F Fc ⟨C', hC'⟩ =>
        Integrable.of_bound (Fc.mul (Complex.continuous_conj.comp (h.continuous_dualCharacter η))).aestronglyMeasurable C'
          (.of_forall fun t => by simpa [h.norm_dualCharacter] using hC' t)
      simp only [cf, sub_mul]
      rw [integral_sub (i1 _ fc ⟨C, hC⟩) (i1 _ c ⟨_, bS⟩), iS, sub_eq_zero]
      rfl
  have e := sub_eq_zero.1 (z 0)
  simp only [LocalHarmonicAnalysis.StrongMultiplicityOne₂.ch, Pi.zero_apply, mul_zero, Finset.sum_const_zero, AddChar.map_zero_eq_one, mul_one] at e
  rw [e]
  exact hs.of_norm.hasSum
end UnitaryWhittaker.Four
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.Four
open SymplecticTransfer UnitaryLift UnitaryWhittaker.UnitaryUnfolding
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (ch IsNondegenerateAdeleCharacter)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {χ : AddChar (AdeleRingProduct E) ℂ}
  {FX : Set (Fin n → AdeleRingProduct E)} {νU : Measure (SiegelUnipotentRadical n (AdeleRingProduct E))} {FU : Set (SiegelUnipotentRadical n (AdeleRingProduct E))}
structure Bc (φ : AdelicOddUnitary E n → ℂ) : Prop where
  cont : Continuous φ
  bd : ∃ C, ∀ g, ‖φ g‖ ≤ C
  inv : ∀ γ ∈ ΓG E n, ∀ g, φ (γ * g) = φ g
theorem Bc.rt {φ : AdelicOddUnitary E n → ℂ} (h : Bc φ) (x : AdelicOddUnitary E n) : Bc (rt x φ) :=
  ⟨h.cont.comp (continuous_mul_const x), let ⟨C, hC⟩ := h.bd; ⟨C, fun g => hC _⟩,
    fun γ hγ g => by simp only [SymplecticTransfer.rt, mul_assoc, h.inv γ hγ]⟩
theorem Bc.sub {φ φ' : AdelicOddUnitary E n → ℂ} (h : Bc φ) (h' : Bc φ') : Bc (φ - φ') :=
  ⟨h.cont.sub h'.cont, let ⟨C, hC⟩ := h.bd; let ⟨C', hC'⟩ := h'.bd;
    ⟨C + C', fun g => (norm_sub_le _ _).trans (add_le_add (hC g) (hC' g))⟩,
    fun γ hγ g => by simp only [Pi.sub_apply, h.inv γ hγ, h'.inv γ hγ]⟩
instance scG : SecondCountableTopology (AdelicOddUnitary E n) := inferInstanceAs (SecondCountableTopology (UnitaryLift.UG (OddFormMatrix n (AdeleRingProduct E))))
instance fcG : FirstCountableTopology (AdelicOddUnitary E n) := TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
theorem emb_cont' : Continuous fun e : SiegelUnipotentRadical n (AdeleRingProduct E) => (emb e.1 : AdelicOddUnitary E n) := emb_cont.comp continuous_subtype_val
theorem nH_mem_UH (c : Skew n (AdeleRingProduct E)) : UnitaryLift.nH c ∈ SiegelUnipotentRadical n (AdeleRingProduct E) := mem_siegelRadical_iff₂.2 ⟨c, rfl⟩
variable (q : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) νU FU)
include q
theorem norm_unipotentAverage_le {φ : AdelicOddUnitary E n → ℂ} {C : ℝ} (hC : ∀ g, ‖φ g‖ ≤ C) (g) : ‖unipotentAverage νU FU φ g‖ ≤ C := by
  have := norm_setIntegral_le_of_norm_le_const (μ := νU) (s := FU) (by simp [q.2.2.1]) (fun e _ => hC (emb e.1 * g))
  unfold unipotentAverage
  simpa [Measure.real, q.2.2.1] using this
theorem integrableOn_comp_emb_mul {φ : AdelicOddUnitary E n → ℂ} (c : Continuous φ) (g) : IntegrableOn (fun e : SiegelUnipotentRadical n (AdeleRingProduct E) => φ (emb e.1 * g)) FU νU := by
  obtain ⟨K, hK, hEK⟩ := q.2.2.2
  have := q.1
  exact ((c.comp (emb_cont'.mul continuous_const)).continuousOn.integrableOn_compact hK).mono_set hEK
theorem continuous_unipotentAverage {φ : AdelicOddUnitary E n → ℂ} (h : Bc φ) : Continuous (unipotentAverage νU FU φ) := by
  have := q.prob
  obtain ⟨C, hC⟩ := h.bd
  refine continuous_of_dominated (bound := fun _ => C) (fun g => ?_) (fun g => .of_forall fun e => hC _)
    (integrable_const _) (.of_forall fun e => h.cont.comp (continuous_const.mul continuous_id))
  exact (h.cont.comp (emb_cont'.mul continuous_const)).aestronglyMeasurable
theorem emb_Γ {φ : AdelicOddUnitary E n → ℂ} (h : ∀ γ ∈ ΓG E n, ∀ g, φ (γ * g) = φ g) (hG : ΓG E n = ΓU _) {γ : AdelicUnitaryNN E n} (hγ : γ ∈ ΓH E n) (g) :
    φ (emb γ * g) = φ g := h _ (hG ▸ emb_ΓU hγ) g
theorem unipotentAverage_emb_nH_mul (hG : ΓG E n = ΓU _) {φ : AdelicOddUnitary E n → ℂ} (h : ∀ γ ∈ ΓG E n, ∀ g, φ (γ * g) = φ g) (c : Skew n (AdeleRingProduct E)) (g) :
    unipotentAverage νU FU φ (emb (UnitaryLift.nH c) * g) = unipotentAverage νU FU φ g := by
  have := q.integral_mul_right (f := fun e => φ (emb e.1 * g)) (fun γ hγ u => by
    rw [Subgroup.coe_mul, map_mul, mul_assoc]; exact emb_Γ q h hG hγ _) ⟨UnitaryLift.nH c, nH_mem_UH c⟩
  simp only [Subgroup.coe_mul, map_mul, mul_assoc] at this
  exact this
theorem unipotentAverage_uX_rational_mul (hG : ΓG E n = ΓU _) {φ : AdelicOddUnitary E n → ℂ} (h : ∀ γ ∈ ΓG E n, ∀ g, φ (γ * g) = φ g) (r : Fin n → E) (g) :
    unipotentAverage νU FU φ (uX (RankinSelbergTheory.rv r) * g) = unipotentAverage νU FU φ g := by
  refine congrArg (fun f : SiegelUnipotentRadical n (AdeleRingProduct E) → ℂ => ∫ e, f e ∂(νU.restrict FU)) (funext fun e => ?_)
  obtain ⟨c, hc⟩ := mem_siegelRadical_iff₂.1 e.2
  rw [← hc, ← mul_assoc, emb_nH_mul_uX_comm, mul_assoc]
  exact h _ (vectorUnipotent_rational_mem_rationalPoints r) _
theorem unipotentAverage_uX_mul_uX (hG : ΓG E n = ΓU _) {φ : AdelicOddUnitary E n → ℂ} (h : ∀ γ ∈ ΓG E n, ∀ g, φ (γ * g) = φ g) (x y : Fin n → AdeleRingProduct E) (g) :
    unipotentAverage νU FU φ (uX x * (uX y * g)) = unipotentAverage νU FU φ (uX (x + y) * g) := by
  rw [← mul_assoc, heisenbergSection_mul, mul_assoc, unipotentAverage_emb_nH_mul q hG h]
theorem isRationallyPeriodic_unipotentAverage (hG : ΓG E n = ΓU _) {φ : AdelicOddUnitary E n → ℂ} (h : ∀ γ ∈ ΓG E n, ∀ g, φ (γ * g) = φ g) (g) :
    IsRationallyPeriodic fun t => unipotentAverage νU FU φ (uX t * g) := fun r t => by
  beta_reduce
  rw [add_comm, ← unipotentAverage_uX_mul_uX q hG h, unipotentAverage_uX_rational_mul q hG h]
omit q in
theorem rt_unipotentAverage (x : AdelicOddUnitary E n) (φ : AdelicOddUnitary E n → ℂ) : rt x (unipotentAverage νU FU φ) = unipotentAverage νU FU (rt x φ) :=
  funext fun g => by simp only [unipotentAverage, SymplecticTransfer.rt, mul_assoc]
theorem key_shift (hG : ΓG E n = ΓU _) {φ : AdelicOddUnitary E n → ℂ} (h : ∀ γ ∈ ΓG E n, ∀ g, φ (γ * g) = φ g) (t s : Fin n → AdeleRingProduct E)
    (a : GL (Fin n) (AdeleRingProduct E)) (g' : AdelicOddUnitary E n) :
    unipotentAverage νU FU φ (uX (t + s ᵥ* a.valᴴ) * (emb (mH a) * g')) =
      unipotentAverage νU FU (rt (g'⁻¹ * uX s * g') φ) (uX t * (emb (mH a) * g')) := by
  rw [← rt_unipotentAverage, ← unipotentAverage_uX_mul_uX q hG h, ← mul_assoc (uX (s ᵥ* a.valᴴ)), vectorUnipotent_vecMul_mul_emb_evenLevi]
  simp only [SymplecticTransfer.rt, mul_assoc, mul_inv_cancel_left]
theorem cfX_unipotentAverage_rt (hps : IsNondegenerateAdeleCharacter χ) (hF : IsAddFundamentalDomain (rationalVectorLattice E n) FX (RankinSelbergTheory.μV E (Fin n))) (hG : ΓG E n = ΓU _) {φ : AdelicOddUnitary E n → ℂ}
    (h : ∀ γ ∈ ΓG E n, ∀ g, φ (γ * g) = φ g) (s : Fin n → AdeleRingProduct E) (a : GL (Fin n) (AdeleRingProduct E)) (g' : AdelicOddUnitary E n) (y : Fin n → E) :
    cfX χ FX (unipotentAverage νU FU (rt (g'⁻¹ * uX s * g') φ)) y (emb (mH a) * g') =
      ch χ y (s ᵥ* a.valᴴ) * cfX χ FX (unipotentAverage νU FU φ) y (emb (mH a) * g') := by
  have := cf_comp_add_right hps hF (isRationallyPeriodic_unipotentAverage q hG h (emb (mH a) * g')) y (s ᵥ* a.valᴴ)
  simp only [key_shift q hG h] at this
  exact this
omit q in
theorem norm_cfX_le (hps : IsNondegenerateAdeleCharacter χ) (h1 : RankinSelbergTheory.μV E (Fin n) FX = 1) {Φ : AdelicOddUnitary E n → ℂ} {C : ℝ} (hC : ∀ g, ‖Φ g‖ ≤ C) (y : Fin n → E) (g) :
    ‖cfX χ FX Φ y g‖ ≤ C := by
  have := norm_setIntegral_le_of_norm_le_const (μ := RankinSelbergTheory.μV E (Fin n)) (s := FX) (C := C)
    (f := fun t => Φ (uX t * g) * conj (ch χ y t)) (by simp [h1]) (fun t _ => by
      rw [norm_mul, Complex.norm_conj, hps.norm_dualCharacter, mul_one]; exact hC _)
  unfold cfX
  simpa [Measure.real, h1] using this
theorem unipotentAverage_sub {φ φ' : AdelicOddUnitary E n → ℂ} (h : Continuous φ) (h' : Continuous φ') (g) :
    unipotentAverage νU FU (φ - φ') g = unipotentAverage νU FU φ g - unipotentAverage νU FU φ' g :=
  integral_sub (integrableOn_comp_emb_mul q h g) (integrableOn_comp_emb_mul q h' g)
theorem cfX_unipotentAverage_sub (hps : IsNondegenerateAdeleCharacter χ) (h1 : RankinSelbergTheory.μV E (Fin n) FX = 1) {φ φ' : AdelicOddUnitary E n → ℂ} (h : Bc φ) (h' : Bc φ') (y : Fin n → E) (g) :
    cfX χ FX (unipotentAverage νU FU (φ - φ')) y g = cfX χ FX (unipotentAverage νU FU φ) y g - cfX χ FX (unipotentAverage νU FU φ') y g := by
  have : IsFiniteMeasure ((RankinSelbergTheory.μV E (Fin n)).restrict FX) := ⟨by simp [h1]⟩
  have i1 : ∀ {ψ : AdelicOddUnitary E n → ℂ}, Bc ψ → Integrable (fun t => unipotentAverage νU FU ψ (uX t * g) * conj (ch χ y t))
      ((RankinSelbergTheory.μV E (Fin n)).restrict FX) := fun {ψ} hψ => by
    obtain ⟨C, hC⟩ := hψ.bd
    exact Integrable.of_bound ((((continuous_unipotentAverage q hψ).comp (continuous_uX.mul continuous_const))).mul
      (Complex.continuous_conj.comp (hps.continuous_dualCharacter y))).aestronglyMeasurable C (.of_forall fun t => by
        rw [norm_mul, Complex.norm_conj, hps.norm_dualCharacter, mul_one]; exact norm_unipotentAverage_le q hC _)
  simp only [cfX, unipotentAverage_sub q h.cont h'.cont, sub_mul]
  exact integral_sub (i1 h) (i1 h')
def DifferenceOperator (x : AdelicOddUnitary E n) : Module.End ℂ (AdelicOddUnitary E n → ℂ) where
  toFun f := rt x f - f
  map_add' f f' := funext fun g => by simp only [SymplecticTransfer.rt, Pi.sub_apply, Pi.add_apply]; ring
  map_smul' c f := funext fun g => by simp only [SymplecticTransfer.rt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
omit q in
theorem differenceOperator_apply (x : AdelicOddUnitary E n) (f : AdelicOddUnitary E n → ℂ) (g) : DifferenceOperator x f g = f (g * x) - f g := rfl
omit q in
theorem Bc.differenceOperator_pow {φ : AdelicOddUnitary E n → ℂ} (h : Bc φ) (x : AdelicOddUnitary E n) (N : ℕ) : Bc ((Four.DifferenceOperator x ^ N) φ) := by
  induction N with
  | zero => exact h
  | succ N ih => rw [pow_succ', Module.End.mul_apply]; exact (ih.rt x).sub ih
theorem cfX_differenceOperator_pow (hps : IsNondegenerateAdeleCharacter χ) (hF : IsAddFundamentalDomain (rationalVectorLattice E n) FX (RankinSelbergTheory.μV E (Fin n))) (h1 : RankinSelbergTheory.μV E (Fin n) FX = 1)
    (hG : ΓG E n = ΓU _) {φ : AdelicOddUnitary E n → ℂ} (h : Bc φ) (s : Fin n → AdeleRingProduct E) (a : GL (Fin n) (AdeleRingProduct E)) (g' : AdelicOddUnitary E n)
    (y : Fin n → E) (N : ℕ) :
    cfX χ FX (unipotentAverage νU FU ((DifferenceOperator (g'⁻¹ * uX s * g') ^ N) φ)) y (emb (mH a) * g') =
      (ch χ y (s ᵥ* a.valᴴ) - 1) ^ N * cfX χ FX (unipotentAverage νU FU φ) y (emb (mH a) * g') := by
  induction N with
  | zero => simp
  | succ N ih =>
    have b := h.differenceOperator_pow (g'⁻¹ * uX s * g') N
    rw [pow_succ', Module.End.mul_apply]
    show cfX χ FX (unipotentAverage νU FU (rt _ _ - _)) y _ = _
    rw [cfX_unipotentAverage_sub q hps h1 (b.rt _) b, cfX_unipotentAverage_rt q hps hF hG b.inv, ih]
    ring
end UnitaryWhittaker.Four
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.Four
open SymplecticTransfer UnitaryLift UnitaryWhittaker.UnitaryUnfolding
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (ch IsNondegenerateAdeleCharacter)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {χ : AddChar (AdeleRingProduct E) ℂ}
  {FX : Set (Fin n → AdeleRingProduct E)} {νU : Measure (SiegelUnipotentRadical n (AdeleRingProduct E))} {FU : Set (SiegelUnipotentRadical n (AdeleRingProduct E))}
theorem emb_evenUnipotent_comm_of_mem_UQ {u : AdelicOddUnitary E n} (hu : u ∈ UQ n n (AdeleRingProduct E)) (c : Skew n (AdeleRingProduct E)) : emb (UnitaryLift.nH c) * u = u * emb (UnitaryLift.nH c) := by
  obtain ⟨d, t, rfl⟩ := exists_eq_emb_evenUnipotent_mul_vectorUnipotent hu
  rw [← mul_assoc, ← map_mul, comm_nH', map_mul, mul_assoc, emb_nH_mul_uX_comm, mul_assoc]
theorem swap_bd {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {F : X → Y → ℂ} (hc : Continuous fun p : X × Y => F p.1 p.2) {C : ℝ} (hC : ∀ x y, ‖F x y‖ ≤ C) :
    ∫ x, ∫ y, F x y ∂ν ∂μ = ∫ y, ∫ x, F x y ∂μ ∂ν :=
  integral_integral_swap (Integrable.of_bound hc.aestronglyMeasurable C (.of_forall fun p => hC p.1 p.2))
variable (q : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) νU FU)
include q
theorem setIntegral_unipotentAverage_eq_zero {φ : AdelicOddUnitary E n → ℂ} (h : Bc φ) {ν : Measure (UQ n n (AdeleRingProduct E))} {D : Set (UQ n n (AdeleRingProduct E))}
    (qD : IsQ (ΓG E n) (UQ n n (AdeleRingProduct E)) ν D) (h0 : ∀ g, ∫ u in D, φ (u.1 * g) ∂ν = 0) (g) :
    ∫ u in D, unipotentAverage νU FU φ (u.1 * g) ∂ν = 0 := by
  have : IsProbabilityMeasure (ν.restrict D) := ⟨by simp [qD.2.2.1]⟩
  have := q.prob
  obtain ⟨C, hC⟩ := h.bd
  have e : ∀ u : UQ n n (AdeleRingProduct E), unipotentAverage νU FU φ (u.1 * g) = ∫ e in FU, φ (u.1 * (emb e.1 * g)) ∂νU := fun u => by
    refine congrArg (fun f : SiegelUnipotentRadical n (AdeleRingProduct E) → ℂ => ∫ e, f e ∂(νU.restrict FU)) (funext fun e => ?_)
    obtain ⟨c, hc⟩ := mem_siegelRadical_iff₂.1 e.2
    rw [← hc, ← mul_assoc, emb_evenUnipotent_comm_of_mem_UQ u.2, mul_assoc]
  simp only [e]
  rw [swap_bd _ _ (F := fun (u : UQ n n (AdeleRingProduct E)) (e : SiegelUnipotentRadical n (AdeleRingProduct E)) => φ (u.1 * (emb e.1 * g))) (by
    exact h.cont.comp ((continuous_subtype_val.comp continuous_fst).mul ((emb_cont'.comp continuous_snd).mul continuous_const)))
    (fun x y => hC _)]
  simp [h0]
theorem c_zero (hps : IsNondegenerateAdeleCharacter χ) (hF : IsAddFundamentalDomain (rationalVectorLattice E n) FX (RankinSelbergTheory.μV E (Fin n))) (h1 : RankinSelbergTheory.μV E (Fin n) FX = 1)
    (hG : ΓG E n = ΓU _) {φ : AdelicOddUnitary E n → ℂ} (h : Bc φ) {ν : Measure (UQ n n (AdeleRingProduct E))} {D : Set (UQ n n (AdeleRingProduct E))}
    (qD : IsQ (ΓG E n) (UQ n n (AdeleRingProduct E)) ν D) (h0 : ∀ g, ∫ u in D, φ (u.1 * g) ∂ν = 0) (g) :
    cfX χ FX (unipotentAverage νU FU φ) 0 g = 0 := by
  have : IsProbabilityMeasure (ν.restrict D) := ⟨by simp [qD.2.2.1]⟩
  have := q.prob
  have : IsFiniteMeasure ((RankinSelbergTheory.μV E (Fin n)).restrict FX) := ⟨by simp [h1]⟩
  obtain ⟨C, hC⟩ := h.bd
  have ac := continuous_unipotentAverage q h
  have k : ∀ u : UQ n n (AdeleRingProduct E), ∫ t in FX, unipotentAverage νU FU φ (u.1 * (uX t * g)) ∂(RankinSelbergTheory.μV E (Fin n)) = cfX χ FX (unipotentAverage νU FU φ) 0 g := fun u => by
    obtain ⟨c, s, hs⟩ := exists_eq_emb_evenUnipotent_mul_vectorUnipotent u.2
    have e : ∀ t, unipotentAverage νU FU φ (u.1 * (uX t * g)) = unipotentAverage νU FU φ (uX (t + s) * g) := fun t => by
      rw [hs, mul_assoc, unipotentAverage_emb_nH_mul q hG h.inv, unipotentAverage_uX_mul_uX q hG h.inv, add_comm]
    simp only [e, cfX, LocalHarmonicAnalysis.StrongMultiplicityOne₂.dualCharacter_zero, map_one, mul_one]
    exact int_shift hF (isRationallyPeriodic_unipotentAverage q hG h.inv g) s
  have z : ∫ t in FX, ∫ u in D, unipotentAverage νU FU φ (u.1 * (uX t * g)) ∂ν ∂(RankinSelbergTheory.μV E (Fin n)) = 0 := by
    simp [setIntegral_unipotentAverage_eq_zero q h qD h0]
  rw [swap_bd _ _ (F := fun (t : AdelicVector₂ E n) (u : UQ n n (AdeleRingProduct E)) => unipotentAverage νU FU φ (u.1 * (uX t * g))) (by
    exact ac.comp ((continuous_subtype_val.comp continuous_snd).mul ((continuous_uX.comp continuous_fst).mul continuous_const)))
    (fun x y => norm_unipotentAverage_le q hC _)] at z
  simpa [k] using z
end UnitaryWhittaker.Four
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryUnfolding
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ aT mem_adelicMaximalCompact_iff)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem star_archimedeanExp_eq (τ : ℝ) : star (LocalHarmonicAnalysis.FlathNumberField.eA τ : AdeleRingProduct E) = LocalHarmonicAnalysis.FlathNumberField.eA τ := by
  refine Prod.ext ?_ (star_one _)
  show star (algebraMap ℝ (ArchimedeanCompletionProduct E) (Real.exp τ)) = algebraMap ℝ (ArchimedeanCompletionProduct E) (Real.exp τ)
  rw [← algebraMap_star_comm, star_trivial]
theorem eq_zero_of_eA_eq_one {τ : ℝ} (h : (LocalHarmonicAnalysis.FlathNumberField.eA τ : AdeleRingProduct E) = 1) : τ = 0 := by
  have := LocalHarmonicAnalysis.FlathNumberField.e_norm (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) τ 1
  rw [mul_one, h, Prod.fst_one, norm_one, mul_one] at this
  exact Real.exp_eq_one_iff τ |>.1 this.symm
theorem t_swap {a : EvenUnitaryGroup n (AdeleRingProduct E)} {t : EvenUnitaryIndex n → ℝ} (ha : a.1.val = diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t i)) (i : EvenUnitaryIndex n) :
    t (Sum.swap i) = -t i := by
  have h := congrFun₂ (show a.1.val * EvenFormMatrix n (AdeleRingProduct E) * a.1.valᴴ = EvenFormMatrix n (AdeleRingProduct E) from a.2) i (Sum.swap i)
  rw [ha, diagonal_conjTranspose, mul_diagonal, diagonal_mul] at h
  have e1 : EvenFormMatrix n (AdeleRingProduct E) i (Sum.swap i) = 1 := by rcases i with i | i <;> simp [EvenFormMatrix]
  rw [e1, mul_one, Pi.star_apply, star_archimedeanExp_eq, ← LocalHarmonicAnalysis.FlathNumberField.e_add] at h
  have := eq_zero_of_eA_eq_one h
  linarith
theorem norm_elim_ge (t : EvenUnitaryIndex n → ℝ) : ‖t‖ ≤ ‖(Sum.elim t 0 : OddUnitaryIndex n → ℝ)‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm (Sum.elim t 0 : OddUnitaryIndex n → ℝ) (.inl i)
theorem sieg_emb {Ω : Set (EvenUnitaryGroup n (AdeleRingProduct E))} {c : ℝ} {h : EvenUnitaryGroup n (AdeleRingProduct E)} {t : EvenUnitaryIndex n → ℝ} (hs : (unitaryDatumH E n).Sieg Ω c h t) :
    (unitaryDatumG E n).Sieg (emb '' Ω) |c| (emb h) (Sum.elim t 0) := by
  obtain ⟨ω, hω, a, k, hk, rfl, ha, hc⟩ := hs
  have hsw := t_swap ha
  have hneg : ∀ i, wtB n (Sum.swap i) = -wtB n i := (unitaryDatumH E n).neg
  refine ⟨emb ω, ⟨ω, hω, rfl⟩, emb a, emb k, emb_mem_unitaryAdelicMaximalCompact hk, by simp only [map_mul], ?_, ?_⟩
  · show fromBlocks a.1.val 0 0 1 = _
    rw [ha]
    ext (i | i) (j | j) <;> simp [diagonal_apply, one_apply, LocalHarmonicAnalysis.FlathNumberField.e_zero]
  · have hc' : ∀ i j, wtB n j < wtB n i → t j - t i ≤ c := hc
    rintro (i | i) (j | j) hij
    · exact (hc' i j hij).trans (le_abs_self c)
    · have hij : (0 : ℤ) < wtB n i := hij
      have := hc' i (Sum.swap i) (by rw [hneg]; omega)
      rw [hsw] at this
      simp only [Sum.elim_inr, Pi.zero_apply, Sum.elim_inl, zero_sub]
      have := neg_abs_le c; have := le_abs_self c
      linarith
    · have hij : wtB n j < 0 := hij
      have := hc' (Sum.swap j) j (by rw [hneg]; omega)
      rw [hsw] at this
      simp only [Sum.elim_inr, Pi.zero_apply, Sum.elim_inl, sub_zero]
      have := neg_abs_le c; have := le_abs_self c
      linarith
    · exact absurd hij (lt_irrefl _)
theorem height_diagonal_le_exp_norm {a : GL ι (AdeleRingProduct E)} {t : ι → ℝ} (ha : a.val = diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t i)) :
    ht a ≤ (1 + Fintype.card ι ^ 2) * Real.exp ‖t‖ := by
  have h2 : ∀ w : AdelicSymplecticBasics.Pl E, max 1 ‖fun i j => AutomorphicRepresentationsGL.ev w ((a.val i j).2)‖ = 1 := fun w => by
    refine max_eq_left ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (pi_norm_le_iff_of_nonneg zero_le_one).2
      fun j => ?_)
    rw [ha]
    by_cases e : i = j
    · subst e; simp [LocalHarmonicAnalysis.FlathNumberField.eA]
    · simp [diagonal_apply_ne _ e]
  have ent : ∀ i j, ‖(a.val i j).1‖ ≤ Real.exp ‖t‖ := fun i j => by
    rw [ha]
    by_cases e : i = j
    · subst e
      rw [diagonal_apply_eq]
      have := LocalHarmonicAnalysis.FlathNumberField.e_norm (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (t i) 1
      rw [mul_one, Prod.fst_one, norm_one, mul_one] at this
      rw [this]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans (norm_le_pi_norm t i))
    · rw [diagonal_apply_ne _ e, Prod.fst_zero, norm_zero]; positivity
  unfold ht
  simp only [h2, finprod_one, mul_one]
  have e1 : 1 ≤ Real.exp ‖t‖ := Real.one_le_exp (norm_nonneg _)
  have : ∑ i, ∑ j, ‖(a.val i j).1‖ ≤ Fintype.card ι ^ 2 * Real.exp ‖t‖ := by
    calc _ ≤ ∑ i : ι, ∑ j : ι, Real.exp ‖t‖ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ent i j
      _ = _ := by simp [Finset.sum_const, Finset.card_univ]; ring
  nlinarith
end UnitaryWhittaker.UnitaryUnfolding
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryUnfolding
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ aT mem_adelicMaximalCompact_iff)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Matrix ι ι (AdeleRingProduct E)}
theorem ht_sieg (u : UnitaryBorelDatum S) (hI : HasIwasawaDecomposition₂ u) (hH : StHt E ι) {Ω : Set (UnitaryLift.UG S)} (hΩ : u.IsΩ Ω) (c : ℝ) :
    ∃ C1 : ℝ, 1 ≤ C1 ∧ ∀ g t, u.Sieg Ω c g t → ht g.1 ≤ C1 * Real.exp ‖t‖ := by
  obtain ⟨h1, hm, hc, -⟩ := hH
  obtain ⟨R1, hR1⟩ := hΩ.1.exists_bound_of_continuousOn (f := fun g : UnitaryLift.UG S => ht g.1)
    (hc.comp continuous_subtype_val).continuousOn
  obtain ⟨R2, hR2⟩ := hI.1.exists_bound_of_continuousOn (f := fun g : UnitaryLift.UG S => ht g.1)
    (hc.comp continuous_subtype_val).continuousOn
  refine ⟨1 + |R1| * |R2| * (1 + Fintype.card ι ^ 2), le_add_of_nonneg_right (by positivity), fun g t hs => ?_⟩
  obtain ⟨ω, hω, a, k, hk, rfl, ha, -⟩ := hs
  have b1 : ht ω.1 ≤ |R1| := (Real.le_norm_self _).trans ((hR1 ω hω).trans (le_abs_self _))
  have b2 : ht k.1 ≤ |R2| := (Real.le_norm_self _).trans ((hR2 k hk).trans (le_abs_self _))
  have b3 := height_diagonal_le_exp_norm (E := E) (a := a.1) ha
  have p1 := h1 ω.1; have p2 := h1 a.1; have p3 := h1 k.1
  have := (hm (ω.1 * a.1) k.1).trans (mul_le_mul_of_nonneg_right (hm ω.1 a.1) (by linarith))
  have e1 : 1 ≤ Real.exp ‖t‖ := Real.one_le_exp (norm_nonneg _)
  calc ht (ω * a * k).1 = ht (ω.1 * a.1 * k.1) := rfl
    _ ≤ ht ω.1 * ht a.1 * ht k.1 := this
    _ ≤ |R1| * ((1 + Fintype.card ι ^ 2) * Real.exp ‖t‖) * |R2| := by gcongr <;> linarith
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (abs_nonneg R1) (abs_nonneg R2)) (by positivity : (0:ℝ) ≤ 1 + Fintype.card ι ^ 2)]
variable {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
theorem cusp_inv {σ : Rep E n} (hσ : IsCusp m σ) {φ : AdelicOddUnitary E n → ℂ} (hφ : φ ∈ σ) {γ : AdelicOddUnitary E n} (hγ : γ ∈ ΓG E n) (g) :
    φ (γ * g) = φ g := (hσ.1.1 hφ).2.1 γ hγ g
theorem cusp_cont {σ : Rep E n} (hσ : IsCusp m σ) {φ : AdelicOddUnitary E n → ℂ} (hφ : φ ∈ σ) : Continuous φ := (hσ.1.1 hφ).1
theorem ent_bd (base : Base) (hU : Unr E) (hpl : PlaceDecomposition ψ n) (hsm : SmoothedVectorProperties ψ m) {σ : Rep E n} {φ : AdelicOddUnitary E n → ℂ}
    (hσ : IsCusp m σ) (hφ : SmV m σ φ) (B r : ℝ) :
    ∃ K0 : ℝ, ∀ 𝓔 : AdelicUnitaryNN E n → ℂ, Aut 𝓔 → (∀ x, ‖𝓔 x‖ ≤ B * ht x.1 ^ r) → ∀ h, ‖φ (emb h) * 𝓔 h‖ ≤ K0 := by
  obtain ⟨hI, hS, hHt, -, -, -⟩ := base
  have hIwa := hI E (EvenUnitaryIndex n) _ (unitaryDatumH E n) hU
  obtain ⟨Ω, c, hΩ, hcov⟩ := hS E (EvenUnitaryIndex n) _ (unitaryDatumH E n) hU
  obtain ⟨C1, hC1, hht⟩ := ht_sieg (unitaryDatumH E n) hIwa (hHt E (EvenUnitaryIndex n)) hΩ c
  set M := max r 0 with hM
  obtain ⟨C, hC⟩ := ((hsm σ hσ).1 φ φ 0 1 hφ hφ).2.2.2.2.2 (emb '' Ω) |c| M (isΩ_emb hΩ)
  refine ⟨|C| * |B| * C1 ^ M, fun 𝓔 h𝓔 hb h => ?_⟩
  obtain ⟨γ, hγ, t, hs⟩ := hcov h
  have hΓ : emb γ ∈ ΓG E n := by rw [hpl.2.2.2.2.2.2.2.2.2.2.1]; exact emb_ΓU hγ
  have e1 : φ (emb h) = φ (emb (γ * h)) := by rw [map_mul, cusp_inv hσ hφ.1 hΓ]
  have e2 : 𝓔 h = 𝓔 (γ * h) := (h𝓔.2 γ hγ h).symm
  have d1 := hC _ _ (sieg_emb hs)
  have d1' : ‖φ (emb h)‖ ≤ |C| * Real.exp (-M * ‖t‖) := by
    rw [e1]
    have m0 : 0 ≤ M := le_max_right _ _
    have : -M * ‖(Sum.elim t 0 : OddUnitaryIndex n → ℝ)‖ ≤ -M * ‖t‖ := by nlinarith [norm_elim_ge t]
    exact d1.trans (mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 this) (Real.exp_pos _).le (abs_nonneg C))
  have h1 := (hHt E (EvenUnitaryIndex n)).1 (γ * h).1
  have d2 : ‖𝓔 h‖ ≤ |B| * (C1 ^ M * Real.exp (M * ‖t‖)) := by
    rw [e2]
    refine (hb _).trans ?_
    have m0 : 0 ≤ M := le_max_right _ _
    have a1 : ht (γ * h).1 ^ r ≤ ht (γ * h).1 ^ M := Real.rpow_le_rpow_of_exponent_le h1 (le_max_left _ _)
    have a2 : ht (γ * h).1 ^ M ≤ (C1 * Real.exp ‖t‖) ^ M := Real.rpow_le_rpow (by linarith) (hht _ _ hs) m0
    rw [Real.mul_rpow (by linarith) (Real.exp_pos _).le, ← Real.exp_mul, mul_comm ‖t‖] at a2
    have a0 : 0 ≤ ht (γ * h).1 ^ r := Real.rpow_nonneg (by linarith) r
    calc B * ht (γ * h).1 ^ r ≤ |B| * ht (γ * h).1 ^ r := mul_le_mul_of_nonneg_right (le_abs_self B) a0
      _ ≤ _ := mul_le_mul_of_nonneg_left (a1.trans a2) (abs_nonneg B)
  rw [norm_mul]
  calc ‖φ (emb h)‖ * ‖𝓔 h‖ ≤ |C| * Real.exp (-M * ‖t‖) * (|B| * (C1 ^ M * Real.exp (M * ‖t‖))) :=
        mul_le_mul d1' d2 (norm_nonneg _) (by positivity)
    _ = |C| * |B| * C1 ^ M * (Real.exp (-M * ‖t‖) * Real.exp (M * ‖t‖)) := by ring
    _ = _ := by rw [← Real.exp_add, show -M * ‖t‖ + M * ‖t‖ = 0 by ring, Real.exp_zero, mul_one]
theorem stEnt (base : Base) (hU : Unr E) (hpl : PlaceDecomposition ψ n) (hsm : SmoothedVectorProperties ψ m) : StEnt m := by
  intro μ D hμ hD σ φ hσ hφ
  have fin : μ D < ⊤ := ((base.2.2.2.1 E (EvenUnitaryIndex n) _ (unitaryDatumH E n) hU).2.2.2.1 μ hμ).2.2 D hD
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using fin⟩
  have φc := cusp_cont hσ hφ.1
  have ce : ∀ 𝓔 : AdelicUnitaryNN E n → ℂ, Continuous 𝓔 → Continuous fun h => φ (emb h) * 𝓔 h := fun 𝓔 h𝓔 =>
    (φc.comp emb_cont).mul h𝓔
  refine ⟨fun 𝓔 B r h𝓔 hb => ?_, fun Et hd ha hg => ?_⟩
  · obtain ⟨K0, hK⟩ := ent_bd base hU hpl hsm hσ hφ B r
    exact Integrable.of_bound (ce 𝓔 h𝓔.1).aestronglyMeasurable K0 (.of_forall (hK 𝓔 h𝓔 hb))
  · refine differentiableOn_univ.1 (RankinSelbergTheory.holo_int isOpen_univ (fun x => ?_) (fun s _ => ?_) fun s₀ _ => ?_)
    · exact ((differentiable_const _).mul (hd x)).differentiableOn
    · exact (ce _ (ha s).1).aestronglyMeasurable
    · obtain ⟨B, r, hB⟩ := hg s₀
      obtain ⟨K0, hK⟩ := ent_bd base hU hpl hsm hσ hφ B r
      exact ⟨fun _ => K0, integrable_const K0, _, hB, .of_forall fun x s hs => hK _ (ha s) hs x⟩
end UnitaryWhittaker.UnitaryUnfolding
end
end
