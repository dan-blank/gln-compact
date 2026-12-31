import Functoriality.SmallRank.AutomorphicForms.SymplecticTransfer.Statement
import Functoriality.SmallRank.PadicGroups.LocalLanglands.HarrisTaylorStatement
section
open NumberField Matrix MeasureTheory Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.Sp
open AdelicSymplecticBasics SymplecticTransfer
open AutomorphicComparison (Rp GLv)
open SymmetricPowerDeduction.Loc
section lc
variable {F : Type} [Field F] [NumberField F] (v : Pl F) (m n : ℕ)
def maximalParabolicCocharacter : Fin (m + n) → ℤ := fun i => if (i : ℕ) < m then 1 else 0
abbrev MaximalParabolicRadical₂ : Subgroup (Sp (m + n) (Fv F v)) := localUnipotentRadicalSp v (maximalParabolicCocharacter m n)
abbrev MaximalParabolicLevi : Subgroup (Sp (m + n) (Fv F v)) := leviSp v (maximalParabolicCocharacter m n)
def w0 : Sp (m + n) (Fv F v) := Classical.epsilon fun w =>
  (∀ u ∈ MaximalParabolicRadical₂ v m n, w⁻¹ * u * w ∈ localUnipotentRadicalSp v (-maximalParabolicCocharacter m n)) ∧ (∀ u ∈ localUnipotentRadicalSp v (-maximalParabolicCocharacter m n), w⁻¹ * u * w ∈ MaximalParabolicRadical₂ v m n) ∧
  ∀ u ∈ unipotentRadicalSp (wtB (m + n)) (Fv F v), u ∈ MaximalParabolicLevi v m n →
    w⁻¹ * u * w ∈ unipotentRadicalSp (wtB (m + n)) (Fv F v) ∧ genericCharacterArg 2⁻¹ (w⁻¹ * u * w) = genericCharacterArg 2⁻¹ u
def dN : Measure (MaximalParabolicRadical₂ v m n) := normalizedHaar _ {u | u.1 ∈ Kv (m + n) v}
variable {v m n}
def Lev (a : GLv (Fin m) v) (h : Sp n (Fv F v)) (l : Sp (m + n) (Fv F v)) : Prop := l ∈ MaximalParabolicLevi v m n ∧
  (∀ i j, l.val (.inl (i.castAdd n)) (.inl (j.castAdd n)) = a.val i j) ∧
  ∀ x y, l.val (Sum.map (Fin.natAdd m) (Fin.natAdd m) x) (Sum.map (Fin.natAdd m) (Fin.natAdd m) y) = h.val x y
variable (ψ : AddChar (Fv F v) Circle) (ρ : Rp (GLv (Fin m) v)) (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ))
def Sec (w : Sp (m + n) (Fv F v)) (z : ℂ) : Set (Sp (m + n) (Fv F v) → ℂ) := {f | FSmooth f ∧
  (∀ u ∈ MaximalParabolicRadical₂ v m n, ∀ g, f (u * g) = f g) ∧ ∀ g, ∃ W ∈ Submodule.span ℂ
    {W : GLv (Fin m) v × Sp n (Fv F v) → ℂ | ∃ W₁ ∈ Wh ρ ψ⁻¹, ∃ W₂ ∈ 𝒲, W = fun p => W₁ p.1 * W₂ p.2},
    ∀ a h l, Lev a h l → f (w * l * w⁻¹ * g) = (‖a.val.det‖ : ℂ) ^ z * W (a, h)}
end lc
section aut
variable {K : SymmetricPowerDeduction.TotallyRealSubfield} {N : ℕ}
def htA (g : AutomorphicRepresentationsGL.GA K.K (Fin N)) : ℝ :=
  (∏ w, max ‖fun a b => (g.1.1 w).val a b‖ ‖fun a b => (g.1.1 w)⁻¹.val a b‖) *
    ∏ᶠ v, max ‖fun a b => AutomorphicRepresentationsGL.ev v (g.2.val a b)‖ ‖fun a b => AutomorphicRepresentationsGL.ev v (g.2⁻¹.val a b)‖
def Stab (U : Submodule ℂ (AutomorphicRepresentationsGL.GA K.K (Fin N) → ℂ)) : Prop := ∀ f ∈ U, (∀ k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K.K N, rt k f ∈ U) ∧
  (∀ h, rt (1, h) f ∈ U) ∧ ∀ w X, lieDerivativeAlong (jR w) X f ∈ U
attribute [local instance 100] LieRing.ofAssociativeRing in
def AFs (V : Submodule ℂ (AutomorphicRepresentationsGL.GA K.K (Fin N) → ℂ)) : Prop := (∀ f ∈ V, (∀ γ g, f (rationalToAdelicGL₄ K.K _ γ * g) = f g) ∧
    Continuous f ∧ (∀ w g, SmoothG fun x => f (g * jR w x)) ∧ IsRightTranslationFinite (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K.K N) f ∧
    ∃ C r : ℝ, ∀ g, ‖f g‖ ≤ C * htA g ^ r) ∧
  ∀ w, ∃ L : Matrix (Fin N) (Fin N) ℝ →ₗ⁅ℝ⁆ Module.End ℝ V, (∀ X f, (L X f).1 = lieDerivativeAlong (jR w) X f.1) ∧
    ∀ f : V, FiniteDimensional ℝ (Submodule.span ℝ ((fun z => UniversalEnvelopingAlgebra.lift ℝ L z f) ''
      Subalgebra.center ℝ (UniversalEnvelopingAlgebra ℝ (Matrix (Fin N) (Fin N) ℝ))))
structure Aut (K : SymmetricPowerDeduction.TotallyRealSubfield) (N : ℕ) where
  V : Submodule ℂ (AutomorphicRepresentationsGL.GA K.K (Fin N) → ℂ)
  W : Submodule ℂ (AutomorphicRepresentationsGL.GA K.K (Fin N) → ℂ)
  af : AFs V
  lt : W < V
  sV : Stab V
  sW : Stab W
  irr : ∀ U, Stab U → W ≤ U → U ≤ V → U = W ∨ U = V
def Aut.Loc (Pi : Aut K N) (v : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K) (ρ : Rp (GLv (Fin N) v)) : Prop := ρ.Good ∧
  ∃ j : ρ.Y →ₗ[ℂ] (AutomorphicRepresentationsGL.GA K.K (Fin N) → ℂ), (∃ y, j y ∉ Pi.W) ∧ ∀ y, j y ∈ Pi.V ∧
    ∀ g, j (ρ.π g y) - rt (finitePlaceEmbeddingGL v g) (j y) ∈ Pi.W
def Aut.Par (Pi : Aut K N) (w : SymmetricPowerDeduction.TotallyRealFieldInfinitePlace K) (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : Prop :=
  ∃ (β : Blocks N) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ),
  (∀ i, Fintype.card (β.B i) = (a i).1.dim) ∧ (Antitone fun i => (a i).2) ∧ φ = Finset.univ.val.map a ∧
  ∃ T : (GL (Fin N) ℝ → ℂ) →ₗ[ℂ] (AutomorphicRepresentationsGL.GA K.K (Fin N) → ℂ), (∃ f ∈ realStandardModule β a ε, T f ∉ Pi.W) ∧ ∀ f ∈ realStandardModule β a ε,
    T f ∈ Pi.V ∧ (∀ k ∈ UnitaryMaximalCompact ℝ (Fin N), T (rt k f) - rt (jR ⟨w, K.tr.isReal w⟩ k) (T f) ∈ Pi.W) ∧
    ∀ X, T (lieDerivativeAlong (MonoidHom.id _) X f) - lieDerivativeAlong (jR ⟨w, K.tr.isReal w⟩) X (T f) ∈ Pi.W
end aut
open SymmetricPowerDeduction
def Red (x : WeilDeligneTheory.Pt) (ψ : AddChar x.K Circle) {n₀ : ℕ} (𝒲₀ : Submodule ℂ (Sp n₀ x.K → ℂ)) (a : WeilDeligneTheory.BoundedIrreducibleWeilCharacter x.k x.P)
    (s : ℝ) : Prop := ∃ (n : ℕ) (D : SymplecticLeviDatum x.v n) (h : D.n0 = n₀), positiveWeightValues D.lam = {1} ∧
  rec' x _ (D.δ 1) = {((a, 0), 0)} ∧ HasWhittakerModel ψ D.σ (h ▸ 𝒲₀) ∧ ¬ IsIrreducibleFunctionSpace (D.Ind fun _ => s)
end AutomorphicRepresentationsGL.Sp
end
end
