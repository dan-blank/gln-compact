import Functoriality.SmallRank.Statements.SolubleTransfers.SerreConjecture
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.Statements.CuspForms.SatakeForm
import Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
section
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
noncomputable section
namespace SolubleTowers.H
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Cb Unif q)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
section mat
variable {A : Type} [CommRing A]
def nn (x : A) : GL (Fin 2) A := ⟨!![1, x; 0, 1], !![1, -x; 0, 1], by simp [one_fin_two], by simp [one_fin_two]⟩
def dd (a d : Aˣ) : GL (Fin 2) A := ⟨!![a, 0; 0, d], !![↑a⁻¹, 0; 0, ↑d⁻¹], by simp [one_fin_two], by simp [one_fin_two]⟩
end mat
variable (F : Type) [Field F] [NumberField F]
abbrev FiniteAdelicGL2₂ : Type := GL (Fin 2) (FiniteAdeles₄ F)
abbrev Pt : Type := RP F → ℂ
abbrev FourierCoefficientFamily : Type := FiniteAdelicGL2₂ F → F → ℂ
variable {F}
def ι : GL (Fin 2) F →* FiniteAdelicGL2₂ F := GeneralLinearGroup.map (algebraMap F (FiniteAdeles₄ F))
def localToFiniteAdelicGL2₂ (v : RamanujanSelberg.Pl F) : GLv (Fin 2) v →* FiniteAdelicGL2₂ F := Units.map (jM v)
def Up (z : Pt F) : Prop := ∀ w, 0 < (z w).im
def Pos (x : F) : Prop := ∀ w, 0 < reE w x
def moebiusAction₃ (g : GL (Fin 2) ℝ) (s : ℂ) : ℂ := (g.val 0 0 * s + g.val 0 1) / (g.val 1 0 * s + g.val 1 1)
def jj (g : GL (Fin 2) ℝ) (s : ℂ) : ℂ := (g.val 1 0 * s + g.val 1 1) / (√g.val.det : ℝ)
def re2 (γ : GL (Fin 2) F) (w : RP F) : GL (Fin 2) ℝ := GeneralLinearGroup.map (reE w) γ
def act (g : RP F → GL (Fin 2) ℝ) (z : Pt F) : Pt F := fun w => moebiusAction₃ (g w) (z w)
def jk (k : ℕ) (g : RP F → GL (Fin 2) ℝ) (z : Pt F) : ℂ := (∏ w, jj (g w) (z w)) ^ k
def ee (ξ : F) (z : Pt F) : ℂ := exp (2 * Real.pi * I * ∑ w, (reE w ξ : ℂ) * z w)
def ser (c : F → ℂ) (z : Pt F) : ℂ := ∑' ξ, c ξ * ee ξ z
def HasPolynomialGrowthCoeffs (c : F → ℂ) : Prop := ∃ (N A : ℕ) (C : ℝ), 0 < N ∧ ∀ ξ, (c ξ ≠ 0 → (ξ = 0 ∨ Pos ξ) ∧ IsIntegral ℤ ((N : F) * ξ)) ∧
  ‖c ξ‖ ≤ C * (1 + ∑ w, |reE w ξ|) ^ A
def IsParallelWeightModularForm (k : ℕ) (a : FourierCoefficientFamily F) : Prop := (∀ g, HasPolynomialGrowthCoeffs (a g)) ∧ ∀ γ : GL (Fin 2) F, Pos γ.val.det → ∀ g z, Up z →
  ser (a (ι γ * g)) (act (re2 γ) z) = jk k (re2 γ) z * ser (a g) z
def Lev (S : Finset (RamanujanSelberg.Pl F)) (K : Subgroup (FiniteAdelicGL2₂ F)) : Prop := IsOpen (K : Set (FiniteAdelicGL2₂ F)) ∧ ∀ v ∉ S, (∀ u ∈ RamanujanSelberg.KO v 2, localToFiniteAdelicGL2₂ v u ∈ K) ∧
  ∀ u ∈ K, GeneralLinearGroup.map (ev v) u ∈ RamanujanSelberg.KO v 2
def IsHilbertCuspForm (k : ℕ) (K : Subgroup (FiniteAdelicGL2₂ F)) (ω : (FiniteAdeles₄ F)ˣ →* ℂˣ) (a : FourierCoefficientFamily F) : Prop := IsParallelWeightModularForm k a ∧ (∀ g, a g 0 = 0) ∧
  (∀ u ∈ K, ∀ g, a (g * u) = a g) ∧ ∀ z g, a (dd z z * g) = (ω z : ℂ) • a g
def ab (y : (FiniteAdeles₄ F)ˣ) : ℝ := ∏ᶠ v, ‖ev v y.val‖
def AA (k : ℕ) (a : FourierCoefficientFamily F) (y : (FiniteAdeles₄ F)ˣ) : ℂ := a (dd y 1) 1 / ((√(ab y) : ℝ) : ℂ) ^ k
def TT {H : Type} [Group H] {V : Type} [AddCommMonoid V] (v : RamanujanSelberg.Pl F) (ϖ : (Fv F v)ˣ) (j : GLv (Fin 2) v →* H) (φ : H → V) (g : H) : V :=
  (∑ᶠ b : 𝓞 F ⧸ v.asIdeal, φ (g * j (nn (algebraMap (𝓞 F) _ b.out) * dd ϖ 1))) + φ (g * j (dd 1 ϖ))
def IsUnitaryFiniteIdeleCharacter (ω : (FiniteAdeles₄ F)ˣ →* ℂˣ) : Prop := ∀ z, ‖(ω z : ℂ)‖ = 1
def mz (s : ℂ) : GL (Fin 2) ℝ := if h : s.im ≠ 0 then nn s.re * dd (Units.mk0 s.im h) 1 else 1
def cl (k : ℕ) (φ : GK F 2 → ℂ) (g : FiniteAdelicGL2₂ F) (z : Pt F) : ℂ := φ ((fun w => mz (z w), 1), g) / (∏ w, ((√(z w).im : ℝ) : ℂ)) ^ k
def IsHolomorphicOfParallelWeight (k : ℕ) (φ : GK F 2 → ℂ) : Prop :=
  (∀ g : GK F 2, (∀ w, 0 < (g.1.1 w).val.det) → φ g * jk k g.1.1 (fun _ => I) = cl k φ g.2 (act g.1.1 fun _ => I)) ∧
  ∀ g z w, Up z → DifferentiableOn ℂ (fun s => cl k φ g (Function.update z w s)) {s | 0 < s.im}
def finitePartInclusionGL2 : FiniteAdelicGL2₂ F →* GK F 2 := MonoidHom.inr _ _
def rd {k : Type} [Field k] (red : ComplexAlgebraicIntegers →+* k) (x : ℂ) : k := if h : IsIntegral ℤ x then red ⟨x, h⟩ else 0
variable (F)
def ForallTotallyReal (P : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], P F
def Red : Prop := ForallTotallyReal fun F _ _ => ∀ K : Subgroup (FiniteAdelicGL2₂ F), IsOpen (K : Set (FiniteAdelicGL2₂ F)) → ∃ (T : Finset (FiniteAdelicGL2₂ F)) (δ : ℝ), 0 < δ ∧
  ∀ (g : FiniteAdelicGL2₂ F) (z : Pt F), Up z → ∃ (γ : GL (Fin 2) F) (t : FiniteAdelicGL2₂ F) (c : (FiniteAdeles₄ F)ˣ), Pos γ.val.det ∧ t ∈ T ∧
    (dd c c * t)⁻¹ * (ι γ * g) ∈ K ∧ ∀ w, δ ≤ (act (re2 γ) z w).im
section theta
variable {F} {J : Type} [Fintype J]
def GramQuadraticForm (S : Matrix J J ℤ) (x : J → F) : F := x ⬝ᵥ (S.map (Int.cast : ℤ → F)) *ᵥ x
def BB (S : Matrix J J ℤ) (x y : J → F) : F := GramQuadraticForm S (x + y) - GramQuadraticForm S x - GramQuadraticForm S y
def lat (J : Type) (t : (FiniteAdeles₄ F)ˣ) (x : J → F) : ℂ := if ∀ j v, ‖ev v (t.val * algebraMap F (FiniteAdeles₄ F) (x j))‖ ≤ 1 then 1 else 0
def K0 (N : ℕ) (u : FiniteAdelicGL2₂ F) : Prop := (∀ i j v, ‖ev v (u.val i j)‖ ≤ 1) ∧ ∀ v, ‖ev v (u.val 1 0)‖ ≤ ‖(N : Fv F v)‖
end theta
def Out : Prop := ForallTotallyReal fun F _ _ => ∀ k (K : Subgroup (FiniteAdelicGL2₂ F)) ω (a : FourierCoefficientFamily F), IsOpen (K : Set (FiniteAdelicGL2₂ F)) → IsUnitaryFiniteIdeleCharacter ω → IsHilbertCuspForm k K ω a → a ≠ 0 →
  ∃ φ : GK F 2 → ℂ, Cb φ ∧ IsHolomorphicOfParallelWeight k φ ∧ (∀ g z, Up z → cl k φ g z = ser (a g) z) ∧
    ∀ (J : Type) [Fintype J] (c : J → ℂ) (h : J → FiniteAdelicGL2₂ F), (∀ g, ∑ j, c j • a (g * h j) = 0) → ∀ g, ∑ j, c j * φ (g * finitePartInclusionGL2 (h j)) = 0
end SolubleTowers.H
end
end
section
open NumberField Filter MeasureTheory Finset
open scoped Classical
noncomputable section
namespace SolubleTowers.HilbertFourierSeries₂
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk

variable {F : Type} [Field F] [NumberField F]

def T (ξ : F) : ℝ := ∑ w, |reE w ξ|
def Lat (M : ℕ) : Set F := {ξ | IsIntegral ℤ ((M : F) * ξ)}
abbrev RingOfIntegersBasisIndex (F : Type) [Field F] [NumberField F] := Module.Free.ChooseBasisIndex ℤ (𝓞 F)

variable [IsTotallyReal F]
instance : IsEmpty (CP F) := ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 w.2) (IsTotallyReal.isReal _)⟩
instance : Nonempty (RP F) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  exact ⟨⟨w, IsTotallyReal.isReal w⟩⟩

def β : Module.Basis (RingOfIntegersBasisIndex F) ℝ (RP F → ℝ) :=
  (mixedEmbedding.latticeBasis F).map (LinearEquiv.prodUnique (R := ℝ))

end SolubleTowers.HilbertFourierSeries₂
end
end
section
open NumberField Filter MeasureTheory Finset
open scoped Classical
noncomputable section
namespace SolubleTowers.HilbertFourierSeries₂
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SolubleTowers.H
variable {F : Type} [Field F] [NumberField F]

abbrev μ1 : Measure ℝ := volume.restrict (Set.Ioc 0 1)
instance : IsProbabilityMeasure μ1 := ⟨by simp⟩

variable [IsTotallyReal F]

instance instCountable_functoriality : Countable F := (integralBasis F).equivFun.injective.countable

def pt (x y : RP F → ℝ) : Pt F := fun w => (x w : ℂ) + (y w : ℂ) * Complex.I

end SolubleTowers.HilbertFourierSeries₂
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology Set
open scoped Classical Pointwise
noncomputable section
namespace SolubleTowers.H.IwasawaDecomposition
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG aT pF eR)
def hh (g : GL (Fin 2) ℝ) : ℝ := g.val.det / (g.val 1 0 ^ 2 + g.val 1 1 ^ 2)
theorem row_pos (g : GL (Fin 2) ℝ) : 0 < g.val 1 0 ^ 2 + g.val 1 1 ^ 2 := by
  by_contra h
  have a : g.val 1 0 = 0 := by nlinarith [sq_nonneg (g.val 1 0), sq_nonneg (g.val 1 1)]
  have b : g.val 1 1 = 0 := by nlinarith [sq_nonneg (g.val 1 0), sq_nonneg (g.val 1 1)]
  exact g.det_ne_zero (by rw [det_fin_two, a, b]; simp)
theorem hh_cont : Continuous hh := Units.continuous_val.matrix_det.div
  (((SymplecticTransfer.gl_entry_cont 1 0).pow 2).add ((SymplecticTransfer.gl_entry_cont 1 1).pow 2)) fun g => (row_pos g).ne'
theorem hh_ne_zero₂ (g : GL (Fin 2) ℝ) : hh g ≠ 0 := div_ne_zero g.det_ne_zero (row_pos g).ne'
variable {F : Type} [Field F] [NumberField F]
def sg (x : Fˣ) (w : RP F) : Prop := 0 < reE w (x : F)
def rp (s : RP F → Prop) : Fˣ := Function.invFun sg s
theorem low {J : Type} [Finite J] (a : J → ℝ) (ha : ∀ j, a j ≠ 0) {C : Set (GL (Fin 2) ℝ)} (h : IsCompact C) :
    ∃ δ, 0 < δ ∧ ∀ j, ∀ y ∈ C, δ ≤ |a j| * |hh y| := by
  have hC : IsCompact (⋃ j, (fun x => |a j| * |hh x|) '' C) :=
    isCompact_iUnion fun s => h.image ((continuous_const_mul _).comp hh_cont.abs)
  obtain ⟨δ, δ0, hδ⟩ := hC.exists_forall_le' continuousOn_id (a := 0) (by
    simp only [mem_iUnion]
    rintro _ ⟨s, b, -, rfl⟩
    exact mul_pos (abs_pos.2 (ha s)) (abs_pos.2 (hh_ne_zero₂ b)))
  exact ⟨δ, δ0, fun j y hy => hδ _ (mem_iUnion.2 ⟨j, y, hy, rfl⟩)⟩
end SolubleTowers.H.IwasawaDecomposition
end
end
section
open Matrix Complex
open scoped ContDiff
noncomputable section
namespace SolubleTowers.H
namespace MatrixExponentialEntries
abbrev MM := Fin 2 → Fin 2 → ℝ
def pp (x : MM) : ℂ := x 0 0 * I + x 0 1
end MatrixExponentialEntries
end SolubleTowers.H
end
end
section
open NumberField IsDedekindDomain Matrix Complex
open scoped Classical
noncomputable section
namespace SolubleTowers.H.QuadraticGaussSums
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
variable {F : Type} [Field F] [NumberField F] {J : Type} [Fintype J] (S : Matrix J J ℤ)

def IsIntegralVector₈ (x : J → F) : Prop := ∀ j, IsIntegral ℤ (x j)
variable {S}
theorem IsIntegralVector₈.add {x y : J → F} (h : IsIntegralVector₈ x) (h' : IsIntegralVector₈ y) : IsIntegralVector₈ (x + y) := fun j => (h j).add (h' j)
theorem IsIntegralVector₈.sub {x y : J → F} (h : IsIntegralVector₈ x) (h' : IsIntegralVector₈ y) : IsIntegralVector₈ (x - y) := fun j => (h j).sub (h' j)
theorem IsIntegralVector₈.Q {x : J → F} (h : IsIntegralVector₈ x) : IsIntegral ℤ (GramQuadraticForm S x) := by
  simp only [GramQuadraticForm, dotProduct, mulVec, map_apply]
  exact .sum _ fun i _ => (h i).mul (.sum _ fun j _ => (isIntegral_algebraMap (R := ℤ) (x := S i j)).mul (h j))
theorem IsIntegralVector₈.B {x y : J → F} (h : IsIntegralVector₈ x) (h' : IsIntegralVector₈ y) : IsIntegral ℤ (BB S x y) := ((h.add h').Q.sub h.Q).sub h'.Q
theorem IsIntegralVector₈.ex {x : J → F} (h : IsIntegralVector₈ x) : ∃ u : J → 𝓞 F, x = fun j => (u j : F) := ⟨fun j => ⟨x j, h j⟩, rfl⟩
def Per (N : ℕ) (φ : (J → F) → ℂ) : Prop := ∀ x u, IsIntegralVector₈ u → φ (x + (N : F) • u) = φ x
variable (S)
variable [IsTotallyReal F]
end SolubleTowers.H.QuadraticGaussSums
end
end
section
open NumberField IsDedekindDomain Matrix Complex
open scoped Classical
noncomputable section
namespace SolubleTowers.H.QuadraticGaussSums
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
variable {F : Type} [Field F] [NumberField F] {J : Type} [Fintype J] (S : Matrix J J ℤ)
variable {S}
abbrev IntegersModSquare₃ (F : Type) [Field F] [NumberField F] (N : ℕ) : Type := 𝓞 F ⧸ Ideal.span {(N : 𝓞 F) ^ 2}
def lf (N : ℕ) (x : J → IntegersModSquare₃ F N) : J → F := fun j => ((x j).out : F) / N
def io (N : ℕ) : (J → 𝓞 F) →+ (J → F) where
  toFun y := fun j => (y j : F) / N
  map_zero' := by funext j; simp
  map_add' x y := by funext j; simp [add_div]
def ch (R : AddSubgroup (J → F)) (x : J → F) : ℂ := if x ∈ R then 1 else 0
variable [IsTotallyReal F]
end SolubleTowers.H.QuadraticGaussSums
end
end
section
open NumberField Matrix AutomorphicRepresentationsGL
open scoped Classical
noncomputable section
namespace SolubleTowers.AdelicCoefficientSystems
open H
section real
variable {s : ℂ}
theorem det_ne (g : GL (Fin 2) ℝ) : g.val.det ≠ 0 := (Matrix.isUnits_det_units g).ne_zero
theorem den_ne (g : GL (Fin 2) ℝ) (hs : 0 < s.im) : (g.val 1 0 : ℂ) * s + g.val 1 1 ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp at him hre
  have hc : g.val 1 0 = 0 := by
    rcases him with h | h
    · exact h
    · exact absurd h hs.ne'
  have hd : g.val 1 1 = 0 := by simpa [hc] using hre
  exact det_ne g (by rw [det_fin_two, hc, hd]; ring)
theorem moebius_im₂ (g : GL (Fin 2) ℝ) (hs : 0 < s.im) : (moebiusAction₃ g s).im = g.val.det * s.im / Complex.normSq ((g.val 1 0 : ℂ) * s + g.val 1 1) := by
  have h := Complex.normSq_pos.2 (den_ne g hs)
  unfold moebiusAction₃
  rw [Complex.div_im, det_fin_two]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  field_simp
  ring
theorem moebius_im_pos (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det) (hs : 0 < s.im) : 0 < (moebiusAction₃ g s).im := by
  rw [moebius_im₂ g hs]
  exact div_pos (mul_pos hg hs) (Complex.normSq_pos.2 (den_ne g hs))
theorem den_mul (g h : GL (Fin 2) ℝ) (hh : 0 < h.val.det) (hs : 0 < s.im) :
    ((g * h).val 1 0 : ℂ) * s + (g * h).val 1 1 = ((g.val 1 0 : ℂ) * moebiusAction₃ h s + g.val 1 1) * ((h.val 1 0 : ℂ) * s + h.val 1 1) := by
  have hD := den_ne h hs
  unfold moebiusAction₃
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  field_simp
  ring
theorem moebius_mul₃ (g h : GL (Fin 2) ℝ) (hh : 0 < h.val.det) (hs : 0 < s.im) : moebiusAction₃ (g * h) s = moebiusAction₃ g (moebiusAction₃ h s) := by
  have hD := den_ne h hs
  have hD2 := den_ne g (moebius_im_pos h hh hs)
  have e := den_mul g h hh hs
  have : moebiusAction₃ (g * h) s = ((g * h).val 0 0 * s + (g * h).val 0 1) / (((g.val 1 0 : ℂ) * moebiusAction₃ h s + g.val 1 1) * ((h.val 1 0 : ℂ) * s + h.val 1 1)) := by
    rw [← e]; rfl
  have e2 : ((g * h).val 0 0 : ℂ) * s + (g * h).val 0 1 = ((g.val 0 0 : ℂ) * moebiusAction₃ h s + g.val 0 1) * ((h.val 1 0 : ℂ) * s + h.val 1 1) := by
    unfold moebiusAction₃
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    push_cast
    field_simp
    ring
  rw [this, e2, mul_div_mul_right _ _ hD]
  rfl
theorem automorphyFactor_mul (g h : GL (Fin 2) ℝ) (hg : 0 < g.val.det) (hh : 0 < h.val.det) (hs : 0 < s.im) : jj (g * h) s = jj g (moebiusAction₃ h s) * jj h s := by
  unfold jj
  rw [den_mul g h hh hs]
  have : √((g * h).val.det) = √g.val.det * √h.val.det := by
    rw [Units.val_mul, det_mul, Real.sqrt_mul hg.le]
  rw [this]
  push_cast
  rw [div_mul_div_comm]
theorem moebius_one₂ : moebiusAction₃ 1 s = s := by simp [moebiusAction₃]
theorem jj_one_eq_one : jj 1 s = 1 := by simp [jj]
end real
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
def HasTotallyPositiveDet₂ (γ : GL (Fin 2) F) : Prop := Pos γ.val.det
theorem realEmbeddingGL2_map_mul (γ δ : GL (Fin 2) F) (w) : re2 (γ * δ) w = re2 γ w * re2 δ w := map_mul _ _ _
theorem realEmbeddingGL2_one (w : RP F) : re2 (1 : GL (Fin 2) F) w = 1 := map_one _
theorem realEmbeddingGL2_det (γ : GL (Fin 2) F) (w) : (re2 γ w).val.det = reE w γ.val.det := ((reE w).map_det γ.val).symm
theorem HasTotallyPositiveDet₂.mul {γ δ : GL (Fin 2) F} (h : HasTotallyPositiveDet₂ γ) (h' : HasTotallyPositiveDet₂ δ) : HasTotallyPositiveDet₂ (γ * δ) := fun w => by
  rw [Units.val_mul, det_mul, map_mul]; exact mul_pos (h w) (h' w)
theorem HasTotallyPositiveDet₂.one : HasTotallyPositiveDet₂ (1 : GL (Fin 2) F) := fun w => by simp
theorem HasTotallyPositiveDet₂.inv {γ : GL (Fin 2) F} (h : HasTotallyPositiveDet₂ γ) : HasTotallyPositiveDet₂ γ⁻¹ := fun w => by
  have : reE w (γ⁻¹).val.det * reE w γ.val.det = 1 := by
    rw [← map_mul, ← det_mul, ← Units.val_mul, inv_mul_cancel]; simp
  exact (mul_pos_iff_of_pos_right (h w)).1 (by rw [this]; exact one_pos)
theorem HasTotallyPositiveDet₂.det {γ : GL (Fin 2) F} (h : HasTotallyPositiveDet₂ γ) (w : RP F) : 0 < (re2 γ w).val.det := by rw [realEmbeddingGL2_det]; exact h w
theorem up_act {γ : GL (Fin 2) F} (h : HasTotallyPositiveDet₂ γ) {z : Pt F} (hz : Up z) : Up (act (re2 γ) z) := fun w => moebius_im_pos _ (h.det w) (hz w)
theorem act_mul {γ δ : GL (Fin 2) F} (h : HasTotallyPositiveDet₂ δ) {z : Pt F} (hz : Up z) : act (re2 (γ * δ)) z = act (re2 γ) (act (re2 δ) z) :=
  funext fun w => by simp only [act, realEmbeddingGL2_map_mul]; exact moebius_mul₃ _ _ (h.det w) (hz w)
theorem act_one (z : Pt F) : act (re2 (1 : GL (Fin 2) F)) z = z := funext fun w => by simp only [act, realEmbeddingGL2_one]; exact moebius_one₂
theorem jk_re2_one_eq_one (k) (z : Pt F) : jk k (re2 (1 : GL (Fin 2) F)) z = 1 := by simp [jk, realEmbeddingGL2_one, jj_one_eq_one]
theorem weightAutomorphyFactor_mul (k) {γ δ : GL (Fin 2) F} (h : HasTotallyPositiveDet₂ γ) (h' : HasTotallyPositiveDet₂ δ) {z : Pt F} (hz : Up z) :
    jk k (re2 (γ * δ)) z = jk k (re2 γ) (act (re2 δ) z) * jk k (re2 δ) z := by
  simp only [jk, ← mul_pow, ← Finset.prod_mul_distrib, realEmbeddingGL2_map_mul]
  congr 1
  exact Finset.prod_congr rfl fun w _ => automorphyFactor_mul _ _ (h.det w) (h'.det w) (hz w)
def R (k : ℕ) (γ : GL (Fin 2) F) (f f' : Pt F → ℂ) : Prop := ∀ z, Up z → f (act (re2 γ) z) = jk k (re2 γ) z * f' z
theorem R.refl (k) (f : Pt F → ℂ) : R k 1 f f := fun z _ => by rw [act_one, jk_re2_one_eq_one, one_mul]
theorem R.eq {k} {f f' : Pt F → ℂ} (h : R k 1 f f') {z} (hz : Up z) : f z = f' z := by
  have := h z hz
  rwa [act_one, jk_re2_one_eq_one, one_mul] at this
theorem R.mul {k} {γ δ : GL (Fin 2) F} {f f' f'' : Pt F → ℂ} (hγ : HasTotallyPositiveDet₂ γ) (hδ : HasTotallyPositiveDet₂ δ) (h : R k γ f f') (h' : R k δ f' f'') : R k (γ * δ) f f'' := fun z hz => by
  rw [act_mul hδ hz, h _ (up_act hδ hz), h' z hz, weightAutomorphyFactor_mul k hγ hδ hz, mul_assoc]
theorem R.inv {k} {γ : GL (Fin 2) F} {f f' : Pt F → ℂ} (hγ : HasTotallyPositiveDet₂ γ) (h : R k γ f f') : R k γ⁻¹ f' f := fun z hz => by
  have h1 := up_act hγ.inv hz
  have e1 : act (re2 γ) (act (re2 γ⁻¹) z) = z := by rw [← act_mul hγ.inv hz, mul_inv_cancel, act_one]
  have h2 := h _ h1
  rw [e1] at h2
  have h3 := weightAutomorphyFactor_mul k hγ hγ.inv hz
  rw [mul_inv_cancel, jk_re2_one_eq_one] at h3
  rw [h2, ← mul_assoc, mul_comm (jk k (re2 γ⁻¹) z), ← h3, one_mul]
end SolubleTowers.AdelicCoefficientSystems
end
end
section
open Matrix Polynomial
noncomputable section
namespace SolubleTowers.AdelicCoefficientSystems
theorem root_ne {p : ℕ} (hp : p.Prime) : ¬ cyclotomic p ℤ ∣ (X - 1 : ℤ[X]) := by
  intro h
  have z := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have h2 := Polynomial.map_dvd (Int.castRingHom ℂ) h
  rw [Polynomial.map_cyclotomic] at h2
  have h3 := eval_dvd (x := Complex.exp (2 * Real.pi * Complex.I / p)) h2
  rw [IsRoot.def.1 (z.isRoot_cyclotomic hp.pos), zero_dvd_iff] at h3
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one, eval_sub, eval_X, eval_one] at h3
  exact z.ne_one hp.one_lt (sub_eq_zero.1 h3)
theorem exA (p : ℕ) (hp : p.Prime) : ∃ A : Matrix (Fin (p - 1)) (Fin (p - 1)) ℤ, A ^ p = 1 ∧ (A - 1).det ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hm : (cyclotomic p ℤ).Monic := cyclotomic.monic p ℤ
  have hpr : Prime (cyclotomic p ℤ) := (cyclotomic.irreducible hp.pos).prime
  have : IsDomain (AdjoinRoot (cyclotomic p ℤ)) := AdjoinRoot.isDomain_of_prime hpr
  have hd : (AdjoinRoot.powerBasis' hm).dim = p - 1 := by
    simp [natDegree_cyclotomic, Nat.totient_prime hp]
  let B : Module.Basis (Fin (p - 1)) ℤ (AdjoinRoot (cyclotomic p ℤ)) := (AdjoinRoot.powerBasis' hm).basis.reindex (finCongr hd)
  have : Module.Free ℤ (AdjoinRoot (cyclotomic p ℤ)) := Module.Free.of_basis B
  have : Module.Finite ℤ (AdjoinRoot (cyclotomic p ℤ)) := Module.Finite.of_basis B
  have hx : (AdjoinRoot.root (cyclotomic p ℤ)) ^ p = 1 := by
    have := congrArg (AdjoinRoot.mk (cyclotomic p ℤ)) (cyclotomic_prime_mul_X_sub_one ℤ p)
    simp only [map_mul, AdjoinRoot.mk_self, zero_mul, map_sub, map_pow, AdjoinRoot.mk_X, map_one] at this
    exact (sub_eq_zero.1 this.symm)
  refine ⟨Algebra.leftMulMatrix B (AdjoinRoot.root _), ?_, ?_⟩
  · rw [← map_pow, hx, map_one]
  · have e : Algebra.leftMulMatrix B (AdjoinRoot.root _) - 1 = Algebra.leftMulMatrix B (AdjoinRoot.root (cyclotomic p ℤ) - 1) := by
      rw [map_sub, map_one]
    rw [e, ← Algebra.norm_eq_matrix_det, Ne, Algebra.norm_eq_zero_iff]
    intro h
    have : AdjoinRoot.mk (cyclotomic p ℤ) (X - 1) = 0 := by simpa using h
    exact root_ne hp (AdjoinRoot.mk_eq_zero.1 this)
end SolubleTowers.AdelicCoefficientSystems
end
end
