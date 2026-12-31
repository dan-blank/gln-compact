import ArtinConjecture.GaloisFields.Statements.Slices.SliceMeasureTransport
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
def ConvolutionIntegrationByParts : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (β f : RamanujanSelberg.G k r → ℂ) (a : LieAlgebraBasisIndex k r),
  IsAdelicTestFunction₂ Sg β → IsSmoothAutomorphicModerateGrowth f → Z.R β (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X f) = fun g => -Z.R (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X β) f g
def DistributionalDerivativeIsDerivative : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (F W : RamanujanSelberg.G k r → ℂ) (a : LieAlgebraBasisIndex k r),
  Continuous F → Continuous W →
  (∀ v ∉ Sg, ∀ y ∈ RamanujanSelberg.KO v r, ∀ g, F (g * RamanujanSelberg.finitePlaceEmbedding v y) = F g ∧ W (g * RamanujanSelberg.finitePlaceEmbedding v y) = W g) →
  (∀ β, IsAdelicTestFunction₂ Sg β → IsAdelicTestFunction₂ Sg (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X β) → Z.R β W = fun g => -Z.R (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X β) F g) →
  ∀ g, HasDerivAt (fun t : ℝ => F (g * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit)) (W g) 0
end ArtinGalois.AutomorphicHeckeAnalysis
namespace ArtinGaloisProofs.OneParameterDerivative
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
theorem emb_comm {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {n : ℕ} (ι1 : A →ₙ+* C) (ι2 : B →ₙ+* C)
    (h : ∀ a b, ι1 a * ι2 b = 0) (x : GL (Fin n) A) (y : GL (Fin n) B) :
    RamanujanSelberg.emb ι1 x * RamanujanSelberg.emb ι2 y = RamanujanSelberg.emb ι2 y * RamanujanSelberg.emb ι1 x := by
  apply Units.ext
  have h1 : ((x : Matrix (Fin n) (Fin n) A) - 1).map ι1 * ((y : Matrix (Fin n) (Fin n) B) - 1).map ι2 = 0 := by
    ext i j; rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun _ _ => by simp only [Matrix.map_apply]; exact h _ _
  have h2 : ((y : Matrix (Fin n) (Fin n) B) - 1).map ι2 * ((x : Matrix (Fin n) (Fin n) A) - 1).map ι1 = 0 := by
    ext i j; rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun _ _ => by simp only [Matrix.map_apply]; rw [mul_comm]; exact h _ _
  simp only [RamanujanSelberg.emb, Units.val_mul, Units.coe_map, MonoidHom.coe_mk, OneHom.coe_mk]
  simp only [add_mul, mul_add, one_mul, mul_one, h1, h2, add_zero]
  abel
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}
theorem fin_arch (v : RamanujanSelberg.Pl k) (y : GL (Fin r) (v.adicCompletion k)) (p : InfinitePlace k) (m : GL (Fin r) ℂ) :
    RamanujanSelberg.finitePlaceEmbedding v y * complexPlaceInclusion₂ p m = complexPlaceInclusion₂ p m * RamanujanSelberg.finitePlaceEmbedding v y := by
  unfold RamanujanSelberg.finitePlaceEmbedding complexPlaceInclusion₂ RamanujanSelberg.infinitePlaceEmbedding
  refine emb_comm _ _ (fun a b => ?_) _ _
  exact Prod.ext (zero_mul _) (mul_zero _)

section asm
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}
theorem hasDerivAt_mul_jC_exp_of_Smo {f : RamanujanSelberg.G k r → ℂ} (hf : IsSmoothAtInfinity₃ f) (a : LieAlgebraBasisIndex k r) (g : RamanujanSelberg.G k r) :
    HasDerivAt (fun t : ℝ => f (g * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit)) (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X f g) 0 :=
  ((hf []).2 a g).hasDerivAt
def Good (Ψ : (RamanujanSelberg.G k r → ℂ) →ₗ[ℂ] (RamanujanSelberg.G k r → ℂ)) (ψ : RamanujanSelberg.G k r → ℂ) : Prop := ∀ (a : LieAlgebraBasisIndex k r) h,
  HasDerivAt (fun t : ℝ => Ψ ψ (h * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit)) (Ψ (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X ψ) h) 0
variable (Ψ : (RamanujanSelberg.G k r → ℂ) →ₗ[ℂ] (RamanujanSelberg.G k r → ℂ))
theorem good_add {ψ₁ ψ₂ : RamanujanSelberg.G k r → ℂ} (s₁ : IsSmoothAtInfinity₃ ψ₁) (s₂ : IsSmoothAtInfinity₃ ψ₂) (g₁ : Good Ψ ψ₁) (g₂ : Good Ψ ψ₂) :
    Good Ψ (ψ₁ + ψ₂) := by
  intro a h
  have e : RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (ψ₁ + ψ₂) = RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X ψ₁ + RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X ψ₂ :=
    funext fun y => ((hasDerivAt_mul_jC_exp_of_Smo s₁ a y).add (hasDerivAt_mul_jC_exp_of_Smo s₂ a y)).deriv
  rw [e, map_add, map_add]
  exact (g₁ a h).add (g₂ a h)
theorem good_smul {ψ : RamanujanSelberg.G k r → ℂ} (s : IsSmoothAtInfinity₃ ψ) (gψ : Good Ψ ψ) (c : ℂ) : Good Ψ (c • ψ) := by
  intro a h
  have e : RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (c • ψ) = c • RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X ψ :=
    funext fun y => ((hasDerivAt_mul_jC_exp_of_Smo s a y).const_mul c).deriv
  rw [e, map_smul, map_smul]
  exact (gψ a h).const_mul c
theorem good_zero : Good Ψ (0 : RamanujanSelberg.G k r → ℂ) := by
  intro a h
  have e : RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (0 : RamanujanSelberg.G k r → ℂ) = 0 := funext fun y => (hasDerivAt_const (0 : ℝ) (0 : ℂ)).deriv
  rw [e, map_zero]
  exact hasDerivAt_const (0 : ℝ) (0 : ℂ)
variable (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (x : Dat k) (V : Submodule ℂ (RamanujanSelberg.G k r → ℂ))
theorem good_eig
    (hB : ∀ β f (a : LieAlgebraBasisIndex k r), IsAdelicTestFunction₂ Sg β → IsSmoothAutomorphicModerateGrowth f →
      Z.R β (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X f) = fun g => -Z.R (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X β) f g)
    (hC : ∀ (F W : RamanujanSelberg.G k r → ℂ) (a : LieAlgebraBasisIndex k r), Continuous F → Continuous W →
      (∀ v ∉ Sg, ∀ y ∈ RamanujanSelberg.KO v r, ∀ g, F (g * RamanujanSelberg.finitePlaceEmbedding v y) = F g ∧ W (g * RamanujanSelberg.finitePlaceEmbedding v y) = W g) →
      (∀ β, IsAdelicTestFunction₂ Sg β → IsAdelicTestFunction₂ Sg (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X β) →
        Z.R β W = fun g => -Z.R (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X β) F g) →
      ∀ g, HasDerivAt (fun t : ℝ => F (g * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit)) (W g) 0)
    (h1 : ∀ φ ∈ V, IsSmoothAutomorphicModerateGrowth φ ∧ (∀ g : RamanujanSelberg.G k r, (fun a => φ (a * g)) ∈ V) ∧ (∀ l, der l φ ∈ V) ∧
      ∀ β, IsAdelicTestFunction₂ Sg β → IsHeckeEigenfunctionAt Sg x φ → Z.R β φ ∈ V)
    (h3 : ∀ φ ∈ V, Continuous (Ψ φ))
    (h4 : ∀ φ ∈ V, ∀ (g : RamanujanSelberg.G k r), Ψ (fun a => φ (a * g)) = fun a => Ψ φ (a * g))
    (h5 : ∀ φ ∈ V, ∀ β, IsAdelicTestFunction₂ Sg β → Z.R β φ ∈ V → Ψ (Z.R β φ) = Z.R β (Ψ φ))
    {φ : RamanujanSelberg.G k r → ℂ} (hφ : φ ∈ V) (he : IsHeckeEigenfunctionAt Sg x φ) : Good Ψ φ := by
  intro a h
  have hlV : RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X φ ∈ V := (h1 φ hφ).2.2.1 [a]
  refine hC (Ψ φ) (Ψ (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X φ)) a (h3 φ hφ) (h3 _ hlV) ?_ ?_ h
  · intro v hv y hy g
    have e1 : (fun b => φ (b * RamanujanSelberg.finitePlaceEmbedding v y)) = φ := funext fun b => (he.2 v hv).2.1 y hy b
    have e2 : (fun b => RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X φ (b * RamanujanSelberg.finitePlaceEmbedding v y)) = RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X φ := by
      funext b
      show deriv (fun t : ℝ => φ (b * RamanujanSelberg.finitePlaceEmbedding v y * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit)) 0 =
        deriv (fun t : ℝ => φ (b * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit)) 0
      congr 1; funext t
      rw [mul_assoc, fin_arch, ← mul_assoc]
      exact (he.2 v hv).2.1 y hy _
    constructor
    · have := congrFun (h4 φ hφ (RamanujanSelberg.finitePlaceEmbedding v y)) g
      rw [e1] at this; exact this.symm
    · have := congrFun (h4 _ hlV (RamanujanSelberg.finitePlaceEmbedding v y)) g
      rw [e2] at this; exact this.symm
  · intro β hβ hlb
    have hb := hB β φ a hβ (h1 φ hφ).1
    have hm1 : Z.R (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X β) φ ∈ V := (h1 φ hφ).2.2.2 _ hlb he
    have hm2 : Z.R β (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X φ) ∈ V := by rw [hb]; exact V.neg_mem hm1
    calc Z.R β (Ψ (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X φ)) = Ψ (Z.R β (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X φ)) := (h5 _ hlV β hβ hm2).symm
      _ = Ψ (-(Z.R (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X β) φ)) := by rw [hb]; rfl
      _ = -(Ψ (Z.R (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X β) φ)) := map_neg _ _
      _ = -(Z.R (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X β) (Ψ φ)) := by rw [h5 φ hφ _ hlb hm1]
      _ = fun g => -Z.R (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X β) (Ψ φ) g := rfl
end asm

end ArtinGaloisProofs.OneParameterDerivative
