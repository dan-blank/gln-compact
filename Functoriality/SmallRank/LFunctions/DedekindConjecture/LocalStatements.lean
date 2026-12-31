import Functoriality.SmallRank.LFunctions.DedekindConjecture.SimpleSupercuspidalType
import Functoriality.SmallRank.Statements.SimpleTraceFormula.AdelicGeneralLinearGroup
import Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
import Functoriality.SmallRank.Statements.Functoriality.MainTheorems
import Functoriality.SmallRank.AutomorphicForms.MaassForms.HeckeEigenvalueBound
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.DedekindDomains.CompletionIntegersAdicComplete
import Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Functoriality.SmallRank.LFunctions.DedekindConjecture.MinimalPolynomial
section
open NumberField Matrix MeasureTheory Polynomial Filter Topology Asymptotics
open scoped Classical ComplexConjugate
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP rationalToAdelicGL₄ finitePlaceEmbeddingGL)
open SimpleTraceFormula (cp GF FiniteAdelicGLAwayFrom₂ SimpleSupercuspidalType IsLocallyConstantCompactSupport₂ BiInv)
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture
section loc
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
def oI (f : GLv (Fin n) v → ℂ) (Φ : (Fin n → Fv F v) → ℂ) (γ : GLv (Fin n) v) (ξ : Fin n → Fv F v) (s : ℂ)
    (x : GLv (Fin n) v) : ℂ := f (x⁻¹ * γ * x) * Φ (ξ ᵥ* x.val) * (‖x.val.det‖ : ℂ) ^ s
def Spl (γ : GLv (Fin n) v) : Prop := ∃ l : Fin n → Fv F v, Function.Injective l ∧ (∀ i, ‖l i - 1‖ < 1) ∧
  γ.val.charpoly = ∏ i, (X - C (l i))
def MatrixCongruenceIndicator (γ : GLv (Fin n) v) (m : ℕ) (g : GLv (Fin n) v) : ℂ := if ∀ i j, ‖(g.val - γ.val) i j‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ m then 1 else 0
def VectorCongruenceIndicator (ξ : Fin n → Fv F v) (m : ℕ) (ζ : Fin n → Fv F v) : ℂ := if ∀ i, ‖ζ i - ξ i‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ m then 1 else 0
variable (v) in
def gv (γ : GL (Fin n) F) : GLv (Fin n) v := cp v (rationalToAdelicGL₄ F _ γ).2
variable (v) in
def xv (ξ : Fin n → F) : Fin n → Fv F v := fun i => algebraMap F _ (ξ i)
def adF (x : GF F n) : ℝ := RankinSelbergTheory.ad (K := F) (ι := Fin n) (1, x)
def oS (S : Finset (Pl F)) (γ : GL (Fin n) F) (ξ : Fin n → F) (s : ℂ) (x : FiniteAdelicGLAwayFrom₂ n S) : ℂ :=
  (if ∀ w ∉ S, (cp w x.1)⁻¹ * gv w γ * cp w x.1 ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) ∧ ‖xv w ξ ᵥ* (cp w x.1).val‖ ≤ 1 then 1 else 0) *
    (adF x.1 : ℂ) ^ s
variable {K : Type} [Field K] [NumberField K] [Algebra F K]
def mat (b : Module.Basis (Fin n) (𝓞 F) (𝓞 K)) (θ : 𝓞 K) : Matrix (Fin n) (Fin n) F := of fun i j => (b.repr (θ * b i) j : F)
def vec (b : Module.Basis (Fin n) (𝓞 F) (𝓞 K)) : Fin n → F := fun j => (b.repr 1 j : F)
end loc
def LocalCuspidalFunctionPlace : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (n : ℕ), 2 ≤ n → ∃ t : SimpleSupercuspidalType v n,
  ∀ [MeasurableSpace (GLv (Fin n) v)] [SimpleTraceFormula.LG (GLv (Fin n) v)] (μ : Measure (GLv (Fin n) v)) [SimpleTraceFormula.IsTwoSidedHaarMeasure μ] γ ξ, Spl γ →
  (cyc γ.val ξ).det ≠ 0 → (∀ s : ℂ, 0 < s.re → Integrable (oI (t.f 0) (SymplecticTransfer.integralVectorIndicator n v) γ ξ s) μ) ∧
    DifferentiableOn ℂ (fun s => ∫ x, oI (t.f 0) (SymplecticTransfer.integralVectorIndicator n v) γ ξ s x ∂μ) {s | 0 < s.re} ∧
    ∀ s : ℂ, 0 < s.re → ¬ IsAlgebraic ℚ ((SymplecticTransfer.qv v : ℂ) ^ (-s)) → ∫ x, oI (t.f 0) (SymplecticTransfer.integralVectorIndicator n v) γ ξ s x ∂μ ≠ 0
def LocalOtherBadPlaces : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (n : ℕ) (γ : GLv (Fin n) v) (ξ : Fin n → Fv F v),
  SymplecticTransfer.IsIntegralMatrix₃ v γ.val → ‖ξ‖ ≤ 1 → (cyc γ.val ξ).det ≠ 0 → ∃ m₀ : ℕ, ∀ m ≥ m₀, IsLocallyConstantCompactSupport₂ (MatrixCongruenceIndicator γ m) ∧ BiInv (SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin n) m) (MatrixCongruenceIndicator γ m) ∧
    (∀ g : GLv (Fin n) v, MatrixCongruenceIndicator 1 m g ≠ 0 ↔ g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin n) m) ∧ VectorCongruenceIndicator ξ m ∈ SymplecticTransfer.SchwartzBruhatSpace n v ∧
    ∀ [MeasurableSpace (GLv (Fin n) v)] [SimpleTraceFormula.LG (GLv (Fin n) v)] (μ : Measure (GLv (Fin n) v)) [SimpleTraceFormula.IsTwoSidedHaarMeasure μ], ∃ c : ℝ, 0 < c ∧
      ∀ s, Integrable (oI (MatrixCongruenceIndicator γ m) (VectorCongruenceIndicator ξ m) γ ξ s) μ ∧ ∫ x, oI (MatrixCongruenceIndicator γ m) (VectorCongruenceIndicator ξ m) γ ξ s x ∂μ = c
open SimpleTraceFormula in
def GoodPlacesPartialZeta : Prop := ∀ (F K : Type) [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] [Field K] [NumberField K] [Algebra F K]
  (n : ℕ) (b : Module.Basis (Fin n) (𝓞 F) (𝓞 K)) (θ : 𝓞 K) (γ : GL (Fin n) F) (S : Finset (Pl F)) (μ : Measure (FiniteAdelicGLAwayFrom₂ n S)),
  γ.val = mat b θ → (∀ v ∉ S, ‖(gv v γ).val.det‖ = 1 ∧ ‖(cyc (gv v γ).val (xv v (vec b))).det‖ = 1) → μ.IsHaarMeasure →
  ∃ (c : ℝ) (T : Finset (Pl K)), 0 < c ∧ ∀ s : ℂ, 1 < s.re → Integrable (oS S γ (vec b) s) μ ∧
    ∫ x, oS S γ (vec b) s x ∂μ = c * (dedekindZeta K s * ∏ w ∈ T, (1 - (SymplecticTransfer.qv w : ℂ) ^ (-s)))
def DegreeOneFieldProperties : Prop := ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = 1 → IsTotallyReal F ∧ Nonempty (Unique (RP F)) ∧
  IsEmpty (CP F) ∧ IsPrincipalIdealRing (𝓞 F) ∧ (∀ v : Pl F, ∃ p : ℕ, p.Prime ∧ SymplecticTransfer.qv v = p) ∧
  (Function.Injective fun v : Pl F => SymplecticTransfer.qv v) ∧ ∀ s : ℂ, 1 < s.re → dedekindZeta F s = riemannZeta s ∧
    HasProd (fun v : Pl F => (1 - (SymplecticTransfer.qv v : ℂ) ^ (-s))⁻¹) (riemannZeta s)
def Theta : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (n : ℕ)
  (b : Module.Basis (Fin n) (𝓞 F) (𝓞 K)) (w : RP F), ∃ V : Set (Pl F), V.Infinite ∧ ∀ v ∈ V, ∃ (θ : 𝓞 K) (γ : GL (Fin n) F),
    γ.val = mat b θ ∧ Irreducible γ.val.charpoly ∧ (cyc γ.val (vec b)).det ≠ 0 ∧ Spl (gv v γ) ∧
    Sep ((rationalToAdelicGL₄ F _ γ).1.1 w).val.charpoly
def IsZetaDivisibleInStrip (E : ℂ → ℂ) : Prop := ∀ s₀ : ℂ, 0 < s₀.re → s₀.re < 1 → E =O[𝓝 s₀] riemannZeta
def ZetaDivisibilityClosure : Prop := (∀ (ι : Type) (l : Filter ι) (E : ι → ℂ → ℂ) (G : ℂ → ℂ), l.NeBot → (∀ i, Differentiable ℂ (E i) ∧ IsZetaDivisibleInStrip (E i)) →
    TendstoLocallyUniformly E G l → IsZetaDivisibleInStrip G) ∧
  (∀ E : ℂ → ℂ, Differentiable ℂ E → (∀ C, IsCompact C → ∀ ε > (0 : ℝ), ∃ E', Differentiable ℂ E' ∧ IsZetaDivisibleInStrip E' ∧ ∀ s ∈ C, ‖E s - E' s‖ ≤ ε) →
    IsZetaDivisibleInStrip E) ∧
  ∀ (ι : Type) (E : ι → ℂ → ℂ), (∀ i, Differentiable ℂ (E i) ∧ IsZetaDivisibleInStrip (E i)) →
    (∀ C, IsCompact C → ∃ b : ι → ℝ, Summable b ∧ ∀ i, ∀ s ∈ C, ‖E i s‖ ≤ b i) →
    (Differentiable ℂ fun s => ∑' i, E i s) ∧ IsZetaDivisibleInStrip fun s => ∑' i, E i s
end DedekindConjecture
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ finitePlaceEmbeddingGL jR Cusp scA aI PsiE UnitaryMaximalCompact)
open SimpleTraceFormula (cp SimpleSupercuspidalType IsLocallyConstantCompactSupport₂ SmI Gam AdelicUnipotentRadicals Triv CuspFn AutomorphicKernel cv adj)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsSmoothBoundedCuspidal RightDerivativesBounded₂ Fix IsRationalFundamentalDomain PartialWhittakerCoefficient χb cb pW Adm AdmΦ IsSec EqualRankIntegral₂ IsLocalFactorData LfK pureTensor₃ lr ad adI)
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture
section defs
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def tf (α : ArchimedeanGL₃ K n → ℂ) (A : GF K n → ℂ) (x : G K n) : ℂ := α x.1 * A x.2
def RightConvolution₄ (μ : Measure (G K n)) (a φ : G K n → ℂ) (g : G K n) : ℂ := ∫ x, a x * φ (g * x) ∂μ
def n2 (μ : Measure (G K n)) (D : Set (G K n)) (φ : G K n → ℂ) : ℝ := (eLpNorm φ 2 (μ.restrict D)).toReal
def IsHaarFundamentalDomainSetting (c : ℝ) (μ : Measure (G K n)) (D : Set (G K n)) : Prop := 0 < n ∧ 0 < c ∧ μ.IsHaarMeasure ∧
  IsFundamentalDomain (Gam K n c) D μ
def SphAt (π : Cusp K (Fin n)) (w : RP K) : Prop := ∃ ψ ∈ π.fin, ψ ≠ 0 ∧ ∀ k ∈ UnitaryMaximalCompact ℝ (Fin n), SymplecticTransfer.rt (jR w k) ψ = ψ
def lamR (π : Cusp K (Fin n)) (w : RP K) : Multiset ℂ := AutomorphicRepresentationsGL.pz (AutomorphicRepresentationsGL.restrictRealParameterToComplex (π.parR w))
def One (w : RP K) : Prop := (∀ w' : RP K, w' = w) ∧ IsEmpty (CP K)
def zI (W W' : ArchimedeanGL₃ K n → ℂ) (Φ : ArchimedeanRowVector K (Fin n) → ℂ) (s : ℂ) (h : ArchimedeanGL₃ K n) : ℂ :=
  W h * W' h * (Φ (RankinSelbergTheory.inf (lr (K := K) (h, 1))) * (adI h : ℂ) ^ s)
def IsUnipotentEquivariant₂ (b : Bool) (W : ArchimedeanGL₃ K n → ℂ) : Prop := ∀ u, LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsArchimedeanUnitriangular u → ∀ g, W (u * g) = cb b u * W g
def Cont (E I : ℂ → ℂ) : Prop := Differentiable ℂ E ∧ ∀ s : ℂ, 1 < s.re → E s = s * (s - 1) * I s
def Pure (b : Bool) (π : Cusp K (Fin n)) (φ : G K n → ℂ) (w : ArchimedeanGL₃ K n → ℂ) (W : ∀ v : Pl K, GLv (Fin n) v → ℂ) : Prop :=
  φ ∈ π.1 ∧ IsSmoothBoundedCuspidal φ ∧ Adm b π W ∧ PartialWhittakerCoefficient (χb K b) 1 φ = pW w W ∧ Continuous w ∧ IsUnipotentEquivariant₂ b w
def AdjointQuotientHolomorphicOffLineOne (π : Cusp K (Fin n)) : Prop := ∃ P Pd ε, IsLocalFactorData π π.dual P Pd ε ∧ ∃ E Q : ℂ → ℂ, Differentiable ℂ E ∧ Differentiable ℂ Q ∧
  (∀ s : ℂ, s.re ≠ 1 → Q s ≠ 0) ∧ LfK P Q fun s => riemannZeta s * E s
def Nice (π : Cusp K (Fin n)) (w : RP K) : Prop := π.Unitary ∧ AdjointQuotientHolomorphicOffLineOne π ∧ ∀ z ∈ lamR π w, z.re = 0
end defs
def SmoothingLinearBound : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (c : ℝ) (μ : Measure (G K n)) D (υ : ArchimedeanGL₃ K n → ℂ) (u : GF K n → ℂ),
  IsHaarFundamentalDomainSetting c μ D → SmI υ → IsLocallyConstantCompactSupport₂ u → ∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ ∀ k, ∃ C : ℝ, 0 ≤ C ∧
    ∀ φ ∈ SymplecticTransfer.C2 (Gam K n c) (AdelicUnipotentRadicals K n) μ D, IsSmoothBoundedCuspidal (RightConvolution₄ μ (tf υ u) φ) ∧ Fix U (RightConvolution₄ μ (tf υ u) φ) ∧ RightDerivativesBounded₂ k (C * n2 μ D φ) (RightConvolution₄ μ (tf υ u) φ)
def OccurringRepresentations : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G K n)) (π : Cusp K (Fin n)) (w : RP K) (v : Pl K)
  (t : SimpleSupercuspidalType v n) (α : ArchimedeanGL₃ K n → ℂ) (A : GF K n → ℂ), 0 < n → One w → μ.IsHaarMeasure → π.Unitary → SmI α → IsLocallyConstantCompactSupport₂ A →
  (∀ k ∈ UnitaryMaximalCompact ℝ (Fin n), ∀ g, α (g * (jR w k).1) = α g) → (∀ j ∈ t.J, ∀ g, A (g * (finitePlaceEmbeddingGL v j).2) = conj (t.χ j) * A g) →
  (∃ φ ∈ π.1, RightConvolution₄ μ (tf α A) φ ≠ 0) → AutomorphicRepresentationsGL.SCusp (π.loc v) ∧ SphAt π w
def SphericalImaginaryInfinitesimalChar : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)) (w : RP K),
  (∀ a ∈ π.parR w, a.2 = 0) → SphAt π w → ∀ z ∈ lamR π w, z.re = 0
def PureTensorZetaDivisibility : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (w₀ : RP K) (μ : Measure (G K n)) DP (π : Cusp K (Fin n))
  φ φ' w w' W W' (Φ : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) Φv E, 0 < n → One w₀ → μ.IsHaarMeasure → IsRationalFundamentalDomain (n - 1) μ DP → Nice π w₀ →
  Pure true π φ w W → Pure false π.dual φ' w' W' → AdmΦ Φv → Cont E (EqualRankIntegral₂ μ DP φ φ' (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv))) → IsZetaDivisibleInStrip E
def SmoothedPureTensorsDense : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (c : ℝ) (μ : Measure (G K n)) D (π : Cusp K (Fin n)) (b : Bool)
  (υ : ArchimedeanGL₃ K n → ℂ) (u : GF K n → ℂ), IsHaarFundamentalDomainSetting c μ D → Triv c π → SmI υ → IsLocallyConstantCompactSupport₂ u → ∀ φ ∈ π.1, ∀ ε > (0 : ℝ), ∃ φ₁ ∈ π.1,
    n2 μ D (φ - φ₁) ≤ ε ∧ RightConvolution₄ μ (tf υ u) φ₁ ∈ Submodule.span ℂ {ψ | ∃ w W, Pure b π ψ w W}
def BoundedContinuation : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G K n)) DP (U : Subgroup (GF K n))
  (Φ : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) Φv, 0 < n → μ.IsHaarMeasure → IsRationalFundamentalDomain (n - 1) μ DP → IsOpen (U : Set (GF K n)) → AdmΦ Φv →
  (Continuous (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv))) ∧ ∀ C₀ : Set ℂ, IsCompact C₀ → ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ φ φ' B B', IsSmoothBoundedCuspidal φ → Fix U φ → RightDerivativesBounded₂ k B φ → IsSmoothBoundedCuspidal φ' → RightDerivativesBounded₂ k B' φ' →
    (∀ (τ : ℝ) g, φ (scA (aI τ) * g) * φ' (scA (aI τ) * g) = φ g * φ' g) →
    (∃ E, Cont E (EqualRankIntegral₂ μ DP φ φ' (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv))) ∧ ∀ s ∈ C₀, ‖E s‖ ≤ C * B * B') ∧ ∀ s ∈ C₀, 1 < s.re → (∀ s' ∈ C₀, 1 < s'.re) →
      IntegrableOn (fun g => φ g * φ' g * (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv) (lr g) * (ad g : ℂ) ^ s)) DP μ ∧
      ∫ g in DP, ‖φ g * φ' g * (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv) (lr g) * (ad g : ℂ) ^ s)‖ ∂μ ≤ C * B * B'
def Van : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (w₀ : RP K) (c : ℝ) (μ : Measure (G K n)) D DP
  (π : Cusp K (Fin n)) (υ : ArchimedeanGL₃ K n → ℂ) (u : GF K n → ℂ) (Φ : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) Φv, IsHaarFundamentalDomainSetting c μ D → One w₀ →
  IsRationalFundamentalDomain (n - 1) μ DP → Triv c π → Nice π w₀ → SmI υ → IsLocallyConstantCompactSupport₂ u → AdmΦ Φv → ∀ φ ∈ π.1, ∀ ψ ∈ π.1, ∀ E,
    Cont E (EqualRankIntegral₂ μ DP (RightConvolution₄ μ (tf υ u) φ) (star (RightConvolution₄ μ (tf υ u) ψ)) (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv))) → IsZetaDivisibleInStrip E
def Spec : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (n : ℕ) (w : RP k) (v : Pl k) (t : SimpleSupercuspidalType v n) (c : ℝ) (μ : Measure (G k n)) D DP
  (α β υ : ArchimedeanGL₃ k n → ℂ) (A B u : GF k n → ℂ) (Φ : SchwartzMap (ArchimedeanRowVector k (Fin n)) ℂ) Φv, Module.finrank ℚ k = 1 → IsHaarFundamentalDomainSetting c μ D →
  IsRationalFundamentalDomain (n - 1) μ DP → SmI α → SmI β → SmI υ → IsLocallyConstantCompactSupport₂ A → IsLocallyConstantCompactSupport₂ B → IsLocallyConstantCompactSupport₂ u → CuspFn (AdelicUnipotentRadicals k n) (tf α A) → CuspFn (AdelicUnipotentRadicals k n) (tf β B) →
  (∀ κ ∈ UnitaryMaximalCompact ℝ (Fin n), ∀ g, α (g * (jR w κ).1) = α g) → (∀ j ∈ t.J, ∀ g, A (g * (finitePlaceEmbeddingGL v j).2) = conj (t.χ j) * A g) → AdmΦ Φv →
  ∃ E, IsZetaDivisibleInStrip E ∧ Cont E fun s => ∫ x in DP, AutomorphicKernel (Gam k n c) (cv μ (cv μ (tf υ u) (tf α A)) (adj (cv μ (tf υ u) (tf β B)))) x x *
    (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv) (lr x) * (ad x : ℂ) ^ s) ∂μ
end DedekindConjecture
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ finitePlaceEmbeddingGL jR Cusp scA aI UnitaryMaximalCompact)
open SimpleTraceFormula (cp SimpleSupercuspidalType IsLocallyConstantCompactSupport₂ SmI Gam AdelicUnipotentRadicals CuspFn AutomorphicKernel cv adj FiniteAdelicGLAwayFrom₂)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain AdmΦ pureTensor₃ lr ad adI act rv)
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture
section defs
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
def FiniteCongruenceTestFunction {v : Pl F} (t : SimpleSupercuspidalType v n) (S : Finset (Pl F)) (m : ℕ) (γ : GL (Fin n) F) (g : GF F n) : ℂ :=
  t.f 0 (cp v g) * (∏ u ∈ S, MatrixCongruenceIndicator (gv u γ) m (cp u g)) * if ∀ u ∉ insert v S, cp u g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n) then 1 else 0
def FiniteSchwartzFunction (S : Finset (Pl F)) (m : ℕ) (ξ : Fin n → F) (u : Pl F) : (Fin n → Fv F u) → ℂ :=
  if u ∈ S then VectorCongruenceIndicator (xv u ξ) m else SymplecticTransfer.integralVectorIndicator n u
def Lev (S : Finset (Pl F)) (m : ℕ) (γ : GL (Fin n) F) : Prop := ∀ u ∈ S, IsLocallyConstantCompactSupport₂ (MatrixCongruenceIndicator (gv u γ) m) ∧
  SimpleTraceFormula.BiInv (SymplecticTransfer.PrincipalCongruenceSubgroupGL u (Fin n) m) (MatrixCongruenceIndicator (gv u γ) m) ∧ ∀ g : GLv (Fin n) u, MatrixCongruenceIndicator 1 m g ≠ 0 ↔ g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL u (Fin n) m
def archimedeanOrbitalIntegrand (f : ArchimedeanGL₃ F n → ℂ) (Φ : ArchimedeanRowVector F (Fin n) → ℂ) (γ : GL (Fin n) F) (ξ : Fin n → F) (s : ℂ) (x : ArchimedeanGL₃ F n) : ℂ :=
  f (x⁻¹ * (rationalToAdelicGL₄ F _ γ).1 * x) * Φ (RankinSelbergTheory.inf (act (K := F) (rv ξ) (x, 1))) * (adI x : ℂ) ^ s
def oG (f : G F n → ℂ) (Φ : AdelicRowVector F (Fin n) → ℂ) (γ : GL (Fin n) F) (ξ : Fin n → F) (s : ℂ) (x : G F n) : ℂ :=
  f (x⁻¹ * rationalToAdelicGL₄ F _ γ * x) * Φ (act (rv ξ) x) * (ad x : ℂ) ^ s
def Iso (c : ℝ) (f : G F n → ℂ) (γ : GL (Fin n) F) : Prop := ∀ (γ' : GL (Fin n) F) (j : ℤ) x,
  f (x⁻¹ * (rationalToAdelicGL₄ F _ γ' * scA (aI c) ^ j) * x) ≠ 0 → j = 0 ∧ γ'.val.charpoly = γ.val.charpoly
end defs
def Arch : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (w : RP F) (γ : GL (Fin n) F) (ξ : Fin n → F) (s₀ : ℂ)
  (ν : Measure (ArchimedeanGL₃ F n)), One w → Sep ((rationalToAdelicGL₄ F _ γ).1.1 w).val.charpoly → (cyc γ.val ξ).det ≠ 0 → ν.IsHaarMeasure →
  ∃ (α β υ : ArchimedeanGL₃ F n → ℂ) (Φ : SchwartzMap (ArchimedeanRowVector F (Fin n)) ℂ), SmI α ∧ SmI β ∧ SmI υ ∧
    (∀ κ ∈ UnitaryMaximalCompact ℝ (Fin n), ∀ g, α (g * (jR w κ).1) = α g) ∧
    let f := cv ν (cv ν υ α) (adj (cv ν υ β))
    Continuous f ∧ HasCompactSupport f ∧ (∀ s, Integrable (archimedeanOrbitalIntegrand f Φ γ ξ s) ν) ∧
      (Differentiable ℂ fun s => ∫ x, archimedeanOrbitalIntegrand f Φ γ ξ s x ∂ν) ∧ ∫ x, archimedeanOrbitalIntegrand f Φ γ ξ s₀ x ∂ν ≠ 0
def Cnv : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (v : Pl F) (t : SimpleSupercuspidalType v n) (S : Finset (Pl F)) (m : ℕ)
  (γ : GL (Fin n) F), 0 < n → v ∉ S → Lev S m γ → IsLocallyConstantCompactSupport₂ (FiniteCongruenceTestFunction t S m γ) ∧ IsLocallyConstantCompactSupport₂ (FiniteCongruenceTestFunction t S m 1) ∧
  (∀ j ∈ t.J, ∀ g, FiniteCongruenceTestFunction t S m γ (g * (finitePlaceEmbeddingGL v j).2) = conj (t.χ j) * FiniteCongruenceTestFunction t S m γ g) ∧
  (∀ α : ArchimedeanGL₃ F n → ℂ, SmI α → CuspFn (AdelicUnipotentRadicals F n) (tf α (FiniteCongruenceTestFunction t S m γ)) ∧ CuspFn (AdelicUnipotentRadicals F n) (tf α (FiniteCongruenceTestFunction t S m 1))) ∧
  ∀ (μ : Measure (G F n)) (ν : Measure (ArchimedeanGL₃ F n)), μ.IsHaarMeasure → ν.IsHaarMeasure → ∃ c : ℝ, 0 < c ∧
    ∀ α β υ : ArchimedeanGL₃ F n → ℂ, SmI α → SmI β → SmI υ →
      cv μ (cv μ (tf υ (FiniteCongruenceTestFunction t S m 1)) (tf α (FiniteCongruenceTestFunction t S m γ))) (adj (cv μ (tf υ (FiniteCongruenceTestFunction t S m 1)) (tf β (FiniteCongruenceTestFunction t S m 1)))) =
        fun x => c * tf (cv ν (cv ν υ α) (adj (cv ν υ β))) (FiniteCongruenceTestFunction t S m γ) x
def ConjugacyClassIsolation : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (v : Pl F) (t : SimpleSupercuspidalType v n) (S : Finset (Pl F))
  (γ : GL (Fin n) F) (f : ArchimedeanGL₃ F n → ℂ), 0 < n → S.Nonempty → v ∉ S → HasCompactSupport f → (∀ u ∈ S, SymplecticTransfer.IsIntegralMatrix₃ u (gv u γ).val) →
  ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, Iso c (tf f (FiniteCongruenceTestFunction t S m γ)) γ
def GeometricSideUnfolding : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (c : ℝ) (μ : Measure (G F n)) DP (f : G F n → ℂ)
  (Φ : AdelicRowVector F (Fin n) → ℂ) (γ : GL (Fin n) F) (ξ : Fin n → F) (s : ℂ), 0 < n → 0 < c → μ.IsHaarMeasure → IsRationalFundamentalDomain (n - 1) μ DP →
  Continuous f → Continuous Φ → Irreducible γ.val.charpoly → ξ ≠ 0 → Iso c f γ → Integrable (oG f Φ γ ξ s) μ →
  ∫ x in DP, AutomorphicKernel (Gam F n c) f x x * (Φ (lr x) * (ad x : ℂ) ^ s) ∂μ = ∫ x, oG f Φ γ ξ s x ∂μ
open SimpleTraceFormula in
def GeometricIntegralFactorization : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (v : Pl F) (S : Finset (Pl F)) (μ : Measure (G F n))
  (ν : Measure (RankinSelbergTheory.ArchimedeanGL₃ F n)) (μv : ∀ u : Pl F, Measure (GLv (Fin n) u)) (μS : Measure (FiniteAdelicGLAwayFrom₂ n (insert v S))), 0 < n → v ∉ S →
  μ.IsHaarMeasure → ν.IsHaarMeasure → (∀ u, (μv u).IsHaarMeasure) → μS.IsHaarMeasure → ∃ c : ℝ, 0 < c ∧
  ∀ (t : SimpleSupercuspidalType v n) (m : ℕ) (γ : GL (Fin n) F) (ξ : Fin n → F) (f : RankinSelbergTheory.ArchimedeanGL₃ F n → ℂ) (Φ : ArchimedeanRowVector F (Fin n) → ℂ) (s : ℂ),
    Integrable (archimedeanOrbitalIntegrand f Φ γ ξ s) ν → Integrable (oI (t.f 0) (SymplecticTransfer.integralVectorIndicator n v) (gv v γ) (xv v ξ) s) (μv v) →
    (∀ u ∈ S, Integrable (oI (MatrixCongruenceIndicator (gv u γ) m) (VectorCongruenceIndicator (xv u ξ) m) (gv u γ) (xv u ξ) s) (μv u)) →
    Integrable (oS (insert v S) γ ξ s) μS →
    Integrable (oG (tf f (FiniteCongruenceTestFunction t S m γ)) (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF (FiniteSchwartzFunction S m ξ))) γ ξ s) μ ∧
    ∫ x, oG (tf f (FiniteCongruenceTestFunction t S m γ)) (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF (FiniteSchwartzFunction S m ξ))) γ ξ s x ∂μ = c * (∫ x, archimedeanOrbitalIntegrand f Φ γ ξ s x ∂ν) *
      (∫ x, oI (t.f 0) (SymplecticTransfer.integralVectorIndicator n v) (gv v γ) (xv v ξ) s x ∂μv v) *
      (∏ u ∈ S, ∫ x, oI (MatrixCongruenceIndicator (gv u γ) m) (VectorCongruenceIndicator (xv u ξ) m) (gv u γ) (xv u ξ) s x ∂μv u) * ∫ x, oS (insert v S) γ ξ s x ∂μS
def Cmp : Prop := ∀ (K : Type) [Field K] [NumberField K] (s₀ : ℂ), 2 ≤ Module.finrank ℚ K → 0 < s₀.re → s₀.im ≠ 0 →
  ∃ E O : ℂ → ℂ, Differentiable ℂ E ∧ IsZetaDivisibleInStrip E ∧ DifferentiableOn ℂ O {s | 0 < s.re} ∧ O s₀ ≠ 0 ∧
    ∀ s : ℂ, 1 < s.re → E s = s * (s - 1) * (O s * dedekindZeta K s)
end DedekindConjecture
end
end
section
open NumberField IsDedekindDomain Polynomial IntermediateField
noncomputable section
namespace DedekindConjecture
namespace deg1
variable {F : Type} [Field F] [NumberField F]
theorem exists_place {p : ℕ} (hp : p.Prime) : ∃ v : AdelicSymplecticBasics.Pl F, (p : 𝓞 F) ∈ v.asIdeal := by
  have hnu : Ideal.span {(p : 𝓞 F)} ≠ ⊤ := by
    intro h
    have h1 := congrArg Ideal.absNorm h
    have e : (p : 𝓞 F) = algebraMap ℤ (𝓞 F) (p : ℤ) := by simp
    rw [Ideal.absNorm_top, Ideal.absNorm_span_singleton, e, Algebra.norm_algebraMap] at h1
    have hd : 0 < Module.finrank ℤ (𝓞 F) := Module.finrank_pos
    rw [Int.natAbs_pow, Int.natAbs_natCast, Nat.pow_eq_one] at h1
    rcases h1 with h1 | h1
    · exact hp.one_lt.ne' h1
    · omega
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hnu
  have hpm : (p : 𝓞 F) ∈ m := hle (Ideal.mem_span_singleton_self _)
  have hne : m ≠ ⊥ := by
    rintro rfl
    exact (Nat.cast_ne_zero.2 hp.ne_zero) ((Ideal.mem_bot).1 hpm)
  exact ⟨⟨m, hm.isPrime, hne⟩, hpm⟩
end deg1
end DedekindConjecture
end
end
section
open NumberField Matrix IsDedekindDomain
open scoped Classical nonZeroDivisors
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.goods
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer (IntegralGLSubgroup IsIntegralMatrix₃)
open AutomorphicComparison (GLv)
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {n : ℕ}

def B (b : Module.Basis (Fin n) (𝓞 F) (𝓞 K)) : Module.Basis (Fin n) F K :=
  haveI := IsIntegralClosure.isLocalization (𝓞 F) F K (𝓞 K)
  b.localizationLocalization F (𝓞 F)⁰ K

def coords (b : Module.Basis (Fin n) (𝓞 F) (𝓞 K)) (α : K) : Fin n → F := fun j => (B b).repr α j

variable (b : Module.Basis (Fin n) (𝓞 F) (𝓞 K))

end DedekindConjecture.goods
end
end
section
open NumberField Matrix IsDedekindDomain
open scoped Classical nonZeroDivisors
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.goods
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer (IntegralGLSubgroup IsIntegralMatrix₃)
open AutomorphicComparison (GLv)
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {n : ℕ}

variable (b : Module.Basis (Fin n) (𝓞 F) (𝓞 K))

def Lam (x : SimpleTraceFormula.GF F n) : Set K := {α | ∀ v, ‖xv v (coords b α) ᵥ* (SimpleTraceFormula.cp v x).val‖ ≤ 1}

def Cond (γ : GL (Fin n) F) (S : Finset (Pl F)) (x : SimpleTraceFormula.GF F n) : Prop := (∀ v ∈ S, SimpleTraceFormula.cp v x = 1) ∧
  ∀ w ∉ S, (SimpleTraceFormula.cp w x)⁻¹ * gv w γ * SimpleTraceFormula.cp w x ∈ IntegralGLSubgroup w (Fin n) ∧ ‖xv w (vec b) ᵥ* (SimpleTraceFormula.cp w x).val‖ ≤ 1

structure Hyp (θ : 𝓞 K) (γ : GL (Fin n) F) (S : Finset (Pl F)) : Prop where
  eq : γ.val = mat b θ
  good : ∀ v ∉ S, ‖(gv v γ).val.det‖ = 1 ∧ ‖(cyc (gv v γ).val (xv v (vec b))).det‖ = 1

variable {b}
variable {θ : 𝓞 K} {γ : GL (Fin n) F} {S : Finset (Pl F)} {x : SimpleTraceFormula.GF F n}

def LatticeSpan (b : Module.Basis (Fin n) (𝓞 F) (𝓞 K)) (x : SimpleTraceFormula.GF F n) : Submodule (𝓞 K) K :=
  Submodule.span (𝓞 K) (Lam b x)

end DedekindConjecture.goods
end
end
