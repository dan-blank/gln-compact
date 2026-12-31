import Mathlib
import AnabelianGeometry.Foundations.Statements.ArtinSchreierPicard.PicardMap
noncomputable section
open Classical Matrix Filter IntermediateField
namespace PadicSections.G.ArtinSchreierPicard
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.ProLSectionsOverRationals PadicSections.G.HR
section D
variable {l : ℕ} [Fact l.Prime] {E : PruferCharEmbedding l} {ι : SectionDatumSenTheory.Qb →+* ℂ_[l]} {e : PruferGroup l → SectionDatumSenTheory.Qb}
abbrev nd (j : ℕ) (y : PruferGroup l) : PruferNode l 3 := pl (mb j y)
abbrev LadicAlgClosure₂ (l : ℕ) [Fact l.Prime] := PadicAlgCl l
abbrev jl (l : ℕ) [Fact l.Prime] : LadicAlgClosure₂ l →+* ℂ_[l] := algebraMap _ _
structure GenericFamilyMember (X : F4 E e) (j m : ℕ) (y : PruferGroup l) (F : Type) [Field F] [Algebra RatFuncAlgebraicClosure₄ F] where
  z : F
  w : F
  T : PicardTorsionBasis l RatFuncAlgebraicClosure₄ F
  i : F →+* MarkedLineTower l a4
  μ : MarkedLineGaloisGroup l a4 → Fin T.w → ℚ_[l]
  A : PicardTorsionPairMatrix T
  c : ℕ
  cv : Cv l j m xO z w ∧ IsTowerLayer₂ (fun u => cO (e u)) i ∧ i z = tM l a4 ∧ IsKummerPairingPicardTorsion (fun u => cO (e u)) i T μ
  rt : ¬ l ∣ c ∧ ∃ u, fr u * (l : ℝ) ^ m = 1 ∧ y = c • u ∧ i w = X.ρ (nd j u)
  dA : ∀ g ∈ EmbeddingFixingSet i, X.d g (nd j y) = qc (μ g) ᵥ* A
def ExtendsTowerAut (g : RatFuncAlgebraicClosure₄ ≃+* RatFuncAlgebraicClosure₄) (π : TripodTowerAut l) : Prop := ∀ z : MarkedLineTower l a3, g z = π z
def ActsOnRootsOfUnityBySign {K : Type} [Field K] (n : ℕ) (h : K → K) (ε : ℤˣ) : Prop := ∀ ζ : K, ζ ^ n = 1 → h ζ = ζ ^ (ε : ℤ)
def IsInvolutionCommutingAction {k F : Type} [Field k] [Field F] [Algebra k F] (l j : ℕ) (y ϱ : k) (z w : F) (s : ConstantPreservingAut₃ k F) (g : k ≃+* k) (ε : ℤˣ) : Prop :=
  if ε = 1 then FixesBaseScalesFibre z w s g ((g ϱ / ϱ) ^ ((l ^ j + 1) / 2)) else ActsByTwistedInvolution y z w s g ((g ϱ * ϱ) ^ ((l ^ j + 1) / 2))
variable {X : F4 E e} {j m : ℕ} {y : PruferGroup l} {F : Type} [Field F] [Algebra RatFuncAlgebraicClosure₄ F]
def IsNormalizedRankTwoRep (G : GenericFamilyMember X j m y F) (U : TripodTowerAut l → NodeMatrixFamily l 3) (ϱ : MarkedLineTower l a3) (R : TripodTowerAut l → M2 l) (c : MarkedLineTower l a3 → ℂ_[l]) : Prop :=
  ϱ ^ l ^ m = tM l a3 ∧ c ϱ = 1 ∧ ∀ π (h : AbsoluteGaloisGroupRat₃) ε, ActsOnConstantsAs π h → ActsOnRootsOfUnityBySign (l ^ m) h ε →
    (∀ g s, ExtendsTowerAut g π → IsInvolutionCommutingAction l j xO (ϱ : RatFuncAlgebraicClosure₄) G.z G.w s g ε → G.T.m s * G.A = G.A * R π) ∧ (∀ a b, R π a b ∈ PadicCyclotomicLayer l m) ∧
    (R π).det = jl l (PadicProModularity.cy l h) ∧ (∀ π' (h' : AbsoluteGaloisGroupRat₃) ε', ActsOnConstantsAs π' h' → ActsOnRootsOfUnityBySign (l ^ m) h' ε' → R (π * π') = R π * R π') ∧
    (ε = 1 → R π * (U π (nd j y))ᵀ = c (π ϱ) • 1 ∧ c (π ϱ) ^ l ^ m = 1)
end D
end PadicSections.G.ArtinSchreierPicard
