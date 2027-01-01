import Mathlib
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.Statement
import Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
import Functoriality.SmallRank.Statements.UnitaryShimura.GeneralLinearGroup
import Functoriality.SmallRank.Statements.UnitaryShimura.Pseudocharacters
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.CuspFormDefs
import Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Statement
import Functoriality.SmallRank.AutomorphicForms.WeightCongruences.AbstractCongruence
import Mathlib.Algebra.Category.Grp.Injective
import Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.Patching
import Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.UnitaryDatum
import Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.RankOneIdempotentLifting
import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.ThorneLifting
import Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Main
import Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.LatticesAndTraceLimits
import Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Functoriality.SmallRank.Adeles.GeneralLinearGroup.RestrictedProduct
import Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.CentralOperators
import Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
section
open Matrix
noncomputable section
namespace HilbertGaloisRepresentation.A.UltrametricIntegers
variable {k : Type} [NormedField k] [IsUltrametricDist k]
def Bd (d : ℝ) (M : Matrix (Fin 2) (Fin 2) k) : Prop := ∀ i j, ‖M i j‖ ≤ d
theorem norm_add_le_of_le_ultrametric₂ {a b : k} {d : ℝ} (ha : ‖a‖ ≤ d) (hb : ‖b‖ ≤ d) : ‖a + b‖ ≤ d :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
theorem Bd.add {d : ℝ} {M M' : Matrix (Fin 2) (Fin 2) k} (h : Bd d M) (h' : Bd d M') : Bd d (M + M') :=
  fun i j => norm_add_le_of_le_ultrametric₂ (h i j) (h' i j)
theorem Bd.mul {a b : ℝ} {M M' : Matrix (Fin 2) (Fin 2) k} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : Bd a M) (h' : Bd b M') :
    Bd (a * b) (M * M') := fun i j => by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  refine norm_add_le_of_le_ultrametric₂ ?_ ?_ <;> (rw [norm_mul]; exact mul_le_mul (h _ _) (h' _ _) (norm_nonneg _) ha)
theorem Bd.mono {a b : ℝ} {M : Matrix (Fin 2) (Fin 2) k} (h : Bd a M) (e : a ≤ b) : Bd b M :=
  fun i j => (h i j).trans e
theorem Bd.one : Bd 1 (1 : Matrix (Fin 2) (Fin 2) k) := fun i j => by
  rw [Matrix.one_apply]; split_ifs <;> simp
theorem Bd.pow {a : ℝ} {M : Matrix (Fin 2) (Fin 2) k} (ha : 0 ≤ a) (a1 : a ≤ 1) (h : Bd a M) (n : ℕ) :
    Bd (a ^ (n + 1)) (M ^ (n + 1)) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [pow_succ M, pow_succ a]; exact ih.mul (pow_nonneg ha _) ha h
theorem Bd.sum {a : ℝ} (ha : 0 ≤ a) {s : Finset ℕ} {f : ℕ → Matrix (Fin 2) (Fin 2) k} (h : ∀ x ∈ s, Bd a (f x)) :
    Bd a (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro i j; simpa using ha
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (h x (by simp)).add (ih fun y hy => h y (by simp [hy]))
end HilbertGaloisRepresentation.A.UltrametricIntegers
end
end
section
open Matrix
open scoped Classical
noncomputable section
namespace HilbertGaloisRepresentation.A.UltrametricIntegers
variable {k : Type} [NormedField k] [IsUltrametricDist k] {N : ℕ}
theorem Bd.trace {d : ℝ} {M : Matrix (Fin 2) (Fin 2) k} (h : Bd d M) : ‖M.trace‖ ≤ d := by
  rw [Matrix.trace_fin_two]; exact norm_add_le_of_le_ultrametric₂ (h 0 0) (h 1 1)
def un (x : k) : GL (Fin 2) k := ⟨!![1, x; 0, 1], !![1, -x; 0, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
theorem norm_sub_one {a b : k} (ha : ‖a‖ = 1) (hb : ‖b‖ < 1) : ‖a - b‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [sub_eq_add_neg]; exact norm_add_le_of_le_ultrametric₂ ha.le (by simpa using hb.le)
  · have := IsUltrametricDist.norm_add_le_max (a - b) b
    rw [sub_add_cancel, ha] at this
    rcases le_max_iff.1 this with h | h
    · exact h
    · linarith
theorem nf {c r s : k} (hc : ‖c‖ ≤ 1) (h : ∀ x : k, ‖x‖ ≤ 1 → ‖x ^ 2 - x - c‖ = 1) (hr : ‖r‖ ≤ 1) (hs : ‖s‖ ≤ 1)
    (p : ‖r‖ = 1 ∨ ‖s‖ = 1) : ‖s ^ 2 - r * s - c * r ^ 2‖ = 1 := by
  by_cases e : ‖r‖ = 1
  · have r0 : r ≠ 0 := by intro h; simp [h] at e
    have : s ^ 2 - r * s - c * r ^ 2 = r ^ 2 * ((s / r) ^ 2 - s / r - c) := by field_simp
    rw [this, norm_mul, norm_pow, e, h _ (by rw [norm_div, e, div_one]; exact hs)]; simp
  · have r1 := lt_of_le_of_ne hr e
    have s1 := p.resolve_left e
    rw [sub_sub]
    refine norm_sub_one (by rw [norm_pow, s1, one_pow]) ?_
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul, s1, mul_one]; exact r1
    · rw [norm_mul, norm_pow]
      have : ‖r‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) r1 two_ne_zero
      exact (mul_le_of_le_one_left (by positivity) hc).trans_lt this
end HilbertGaloisRepresentation.A.UltrametricIntegers
end
end
section
open scoped NumberField Classical Matrix
open NumberField IsDedekindDomain Filter Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicComparison (Rp GLv)
open QuaternionJacquetLanglands (U2 FormsOfLevel₃ FormsOfOpenLevel Const Has IsIsotypic₂ IsSplitPlaceEmbedding pw IntegralUnitaryLevel LocalUnitarySubgroup)
open UnitarySimilitudeShimura (GLw KOs EigV hk subgroupFixedVectors HeckeIndicator₂ SplitE Over CrisBox qw Far)
open LocalHarmonicAnalysis.LinkedSegments (cl supp)
noncomputable section
namespace HilbertGaloisRepresentation.A
structure CMQuaternionData : Type 1 where
  F : Fld
  K : Fld
  E₀ : Fld
  [nF : NumberField F]
  [nK : NumberField K]
  [tr : IsTotallyReal F]
  [cm : IsCMField K]
  le : F ≤ K
  two : letI := (IntermediateField.inclusion le).toRingHom.toAlgebra; Module.finrank F K = 2
  base : UnitarySimilitudeShimura.Base K E₀
  unr : UnitarySimilitudeShimura.Unr K
  C : AdConj K
  Q : QuaternionJacquetLanglands.Quat F
attribute [instance] CMQuaternionData.nF CMQuaternionData.nK CMQuaternionData.tr CMQuaternionData.cm
namespace CMQuaternionData
variable (d : CMQuaternionData)
instance alg : Algebra d.F d.K := (IntermediateField.inclusion d.le).toRingHom.toAlgebra
abbrev Γ : Type := U2 d.C
abbrev Δ : Subgroup d.Γ := QuaternionJacquetLanglands.Quat.ΔU d.C d.Q
abbrev ρ {w : Pl d.K} (i : GLw w 2 →* d.Γ) : GLw w 2 →* Module.End ℂ (d.Γ → ℂ) := (UnitarySimilitudeShimura.rt d.Γ).comp i
def At (U : Subgroup d.Γ) {w : Pl d.K} (i : GLw w 2 →* d.Γ) (J : Subgroup (GLw w 2)) : Prop :=
  IsSplitPlaceEmbedding d.C w i ∧ (∀ u ∈ U, pw d.C w u ∈ J) ∧ ∀ k ∈ J, i k ∈ U
def IsOpenCompactLevel (U : Subgroup d.Γ) : Prop := IsOpen (U : Set d.Γ) ∧ IsCompact (U : Set d.Γ)
structure IsHeckeEigenform (U : Subgroup d.Γ) (f : d.Γ → ℂ) (α : Pl d.K → Fin 2 → ℂ) : Prop where
  oc : d.IsOpenCompactLevel U
  mem : f ∈ FormsOfLevel₃ d.Δ ℂ U
  ne : f ≠ 0
  eig : ∀ w i, SplitE d.E₀ w → d.At U i (KOs w 2) → EigV w 2 (d.ρ i) f (α w)
def Gen (U : Subgroup d.Γ) (α : Pl d.K → Fin 2 → ℂ) : Prop :=
  ∀ w i, SplitE d.E₀ w → d.At U i (KOs w 2) → ∀ a b, α w a ≠ qw w * α w b
def IsIsotypicPiece (x : Submodule ℂ (d.Γ → ℂ)) : Prop := x ≤ FormsOfOpenLevel d.Δ ℂ ∧ (∀ g, ∀ f ∈ x, SymplecticTransfer.rt g f ∈ x) ∧
  ∀ w i, conjPlace d.K w ≠ w → IsSplitPlaceEmbedding d.C w i → ∃ σ : Rp (GLv (Fin 2) w), σ.Good ∧ Has i x σ ∧ IsIsotypic₂ i x σ
def Det (f : d.Γ → ℂ) : Prop := ∀ g : d.Γ, g.1.val.det = 1 → SymplecticTransfer.rt g f = f
variable {l : ℕ} [Fact l.Prime]
def IsAttachedAtGoodPlaces (ι : Ql l ≃+* ℂ) (U : Subgroup d.Γ) (α : Pl d.K → Fin 2 → ℂ) (good : Pl d.K → Prop) (r : Rep 2 (Ol l)) : Prop :=
  IsRep (Gal d.K) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal d.K) (gen r) ∧ ∀ w i (v : Over d.K w), SplitE d.E₀ w → d.At U i (KOs w 2) →
    good w → (l : Zb) ∉ v.P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι d.K v.P r (∏ a, (X - Polynomial.C (α w a)))
def trI {s : Pl d.K} (i : GLw s 2 →* d.Γ) (f : d.Γ → ℂ) : d.Γ → ℂ :=
  ∑ᶠ k : KOs s 2 ⧸ (AutomorphicRepresentationsGL.Iw s 2).subgroupOf (KOs s 2), SymplecticTransfer.rt (i k.out.1) f
def New {s : Pl d.K} (i : GLw s 2 →* d.Γ) (f : d.Γ → ℂ) : Prop := d.trI i f = 0 ∧ ∀ η : GLw s 2,
  η.val = !![0, 1; (SymplecticTransfer.unif s : DefiniteUnitaryGroup.Ew d.K s), 0] → d.trI i (SymplecticTransfer.rt (i η) f) = 0
def placeUnder₈ (P : Ideal Zb) (hP : P.IsMaximal) : Pl d.K := (PolarisedDeformation.pt d.K P hP).v
end CMQuaternionData
structure AdelicUnitaryGroupFacts (d : CMQuaternionData) : Prop where
  top : IsTopologicalGroup d.Γ
  inc : ∀ w, conjPlace d.K w ≠ w → ∃ i : GLw w 2 →* d.Γ, IsSplitPlaceEmbedding d.C w i ∧ Continuous i ∧ Continuous (pw d.C w) ∧
    (∀ h g, pw d.C w g = 1 → Commute (i h) g) ∧ (∀ i', IsSplitPlaceEmbedding d.C w i' → i' = i) ∧
    (∀ h, h.val.det = 1 → (i h).1.val.det = 1) ∧ ∀ δ ∈ d.Δ, pw d.C w δ = 1 → δ = 1
  good : ∀ U, d.IsOpenCompactLevel U → ∀ᶠ w in cofinite, ∀ i, conjPlace d.K w ≠ w → IsSplitPlaceEmbedding d.C w i → d.At U i (KOs w 2)
  cls : ∀ U : Subgroup d.Γ, IsOpen (U : Set d.Γ) → ∃ Y : Finset d.Γ, ∀ g, ∃ δ ∈ d.Δ, ∃ y ∈ Y, ∃ u ∈ U, g = δ * y * u
  fin : ∀ U : Subgroup d.Γ, IsCompact (U : Set d.Γ) → ∀ g, {u | u ∈ U ∧ g * u * g⁻¹ ∈ d.Δ}.Finite
  lev : ∀ f ∈ FormsOfOpenLevel d.Δ ℂ, ∃ U, d.IsOpenCompactLevel U ∧ f ∈ FormsOfLevel₃ d.Δ ℂ U
  sa : ∀ w i (U : Subgroup d.Γ) (g : d.Γ), conjPlace d.K w ≠ w → IsSplitPlaceEmbedding d.C w i → IsOpen (U : Set d.Γ) → g.1.val.det = 1 →
    ∃ δ ∈ d.Δ, ∃ h : GLw w 2, h.val.det = 1 ∧ ∃ u ∈ U, g = δ * i h * u
  span : ∀ U, d.IsOpenCompactLevel U → FormsOfLevel₃ d.Δ ℂ U ≤ ⨆ x ∈ {x | d.IsIsotypicPiece x}, x ⊓ FormsOfLevel₃ d.Δ ℂ U
  scal : ∀ x w i, d.IsIsotypicPiece x → conjPlace d.K w ≠ w → IsSplitPlaceEmbedding d.C w i → ∃ α, ∀ f ∈ x, f ∈ subgroupFixedVectors (KOs w 2) (d.ρ i) →
    EigV w 2 (d.ρ i) f α
def AllAdelicUnitaryGroupFacts : Prop := ∀ d, AdelicUnitaryGroupFacts d
def SatakeRatioForcesDetOneInvariance : Prop := ∀ (d : CMQuaternionData) U f α, AdelicUnitaryGroupFacts d → d.IsHeckeEigenform U f α → ¬ d.Det f → d.Gen U α
def Vals {l : ℕ} [Fact l.Prime] (d : CMQuaternionData) (ι : Ql l ≃+* ℂ) (R : Finset (Pl d.K)) (α : Pl d.K → Fin 2 → ℂ)
    (a : Pl d.K × Fin 2 → Ol l) : Prop := ∀ w ∉ R, SplitE d.E₀ w →
  ι (a (w, 0)) = α w 0 + α w 1 ∧ qw w * ι (a (w, 1)) = α w 0 * α w 1
def Cong {l : ℕ} [Fact l.Prime] (d : CMQuaternionData) (ι : Ql l ≃+* ℂ) (m : ℕ) (R : Finset (Pl d.K)) (a : Pl d.K × Fin 2 → Ol l)
    {J : Type} (β : J → Pl d.K → Fin 2 → ℂ) : Prop := ∃ b : J → Pl d.K × Fin 2 → Ol l, (∀ j, Vals d ι R (β j) (b j)) ∧
  ∀ Q : MvPolynomial {p : Pl d.K × Fin 2 // p.1 ∉ R ∧ SplitE d.E₀ p.1} (Ol l),
    (∀ j, MvPolynomial.eval (fun p => b j p.1) Q = 0) → (l : Ol l) ^ m ∣ MvPolynomial.eval (fun p => a p.1) Q
def Out (d : CMQuaternionData) (U : Subgroup d.Γ) (R : Finset (Pl d.K)) : Prop :=
  ∀ w ∉ R, ∀ i, SplitE d.E₀ w → IsSplitPlaceEmbedding d.C w i → d.At U i (KOs w 2)
def EigenvalueIntegrality₂ : Prop := ∀ (d : CMQuaternionData) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) U f α R, AdelicUnitaryGroupFacts d → d.IsHeckeEigenform U f α → Out d U R →
  ∃ a, Vals d ι R α a ∧ ∃ M : Subfield ℂ, FiniteDimensional ℚ M ∧ ∀ w ∉ R, SplitE d.E₀ w → ∀ j, ι (a (w, j)) ∈ M
def ScLoc : Prop := ∀ (K : Type) [Field K] [NumberField K] (s : Pl K) (l : ℕ), l.Prime → (l : 𝓞 K) ∈ s.asIdeal →
  ∀ (m : ℕ) (V : Subgroup (GLw s 2)), IsOpen (V : Set (GLw s 2)) → ∃ (J : Subgroup (GLw s 2))
    (a : J →* Multiplicative (ZMod (l ^ m))), J ≤ V ∧ IsOpen (J : Set (GLw s 2)) ∧ IsCompact (J : Set (GLw s 2)) ∧
    (∀ g ∈ J, IsOfFinOrder g → g = 1) ∧ Function.Surjective a ∧ IsOpen (a.ker.map J.subtype : Set (GLw s 2)) ∧
    ∀ (χ : Multiplicative (ZMod (l ^ m)) →* ℂˣ) (σ : Rp (GLv (Fin 2) s)) (y : σ.Y), χ ≠ 1 → σ.Good → y ≠ 0 →
      (∀ g : J, σ.π g.1 y = (χ (a g) : ℂ) • y) → AutomorphicRepresentationsGL.SC σ
def SupercuspidalCongruence₂ : Prop := ∀ (d : CMQuaternionData) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) U f α R a (s : Pl d.K) (i : GLw s 2 →* d.Γ) (m : ℕ),
  AdelicUnitaryGroupFacts d → d.IsHeckeEigenform U f α → Out d U R → Vals d ι R α a → SplitE d.E₀ s → IsSplitPlaceEmbedding d.C s i → (l : 𝓞 d.K) ∈ s.asIdeal →
  s ∈ R → conjPlace d.K s ∈ R → ∃ (U' : Subgroup d.Γ) (J : Type) (_ : Fintype J) (x : J → Submodule ℂ (d.Γ → ℂ))
    (g : J → d.Γ → ℂ) (β : J → Pl d.K → Fin 2 → ℂ), Out d U' R ∧ Cong d ι m R a β ∧ ∀ j, d.IsIsotypicPiece (x j) ∧ g j ∈ x j ∧
      d.IsHeckeEigenform U' (g j) (β j) ∧ ¬ d.Det (g j) ∧ ∃ σ : Rp (GLv (Fin 2) s), AutomorphicRepresentationsGL.SC σ ∧ Has i (x j) σ ∧ IsIsotypic₂ i (x j) σ
def CrystallineLimit : Prop := ∀ (l : ℕ) [Fact l.Prime] (N b : ℕ) (k : Fld) [NumberField k] (P : Ideal Zb) (r : Rep N (Ol l)),
  P.IsMaximal → (l : Zb) ∈ P → IsRep (Gal k) r → Irr (Gal k) (red r) →
  (∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (ρ : J → Rep N (Ol l)) (D : Set G), D ⊆ Gal k ∧ (Gal k : Set G) ⊆ closure D ∧
    (∀ j, IsRep (Gal k) (ρ j) ∧ TameTaylorWilesSystems.Box N b k P (ρ j)) ∧ ∀ Q : MvPolynomial D (Ol l),
      (∀ j, MvPolynomial.eval (fun g : D => (ρ j g).val.trace) Q = 0) →
      (l : Ol l) ^ m ∣ MvPolynomial.eval (fun g : D => (r g).val.trace) Q) → TameTaylorWilesSystems.Box N b k P r
def UnitaryGaloisRepCrystalline : Prop := ∀ (d : CMQuaternionData) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) U f α (R : Finset (Pl d.K)) (r : Rep 2 (Ol l)),
  l ≠ 2 → d.IsHeckeEigenform U f α → ¬ d.Det f → IsRep (Gal d.K) r → Irr (Gal d.K) (red r) →
  (∀ w i (v : Over d.K w), w ∉ R → SplitE d.E₀ w → d.At U i (KOs w 2) → (l : Zb) ∉ v.P → ∀ φ, IsFrob d.K v.P φ →
    ι (gen r φ⁻¹).val.trace = α w 0 + α w 1 ∧ ι (gen r φ⁻¹).val.det = α w 0 * α w 1) →
  (∃ g ∈ Gal d.K, ‖eps l g + 1‖ < 1 ∧ (red r g).val.trace = 0) →
  ∀ w i (v : Over d.K w), SplitE d.E₀ w → d.At U i (KOs w 2) → (l : Zb) ∈ v.P → TameTaylorWilesSystems.Box 2 1 d.K v.P r
def NotDet : Prop := ∀ (d : CMQuaternionData) σ χ, Const d.Q.Γ σ → QuaternionJacquetLanglands.Pair σ χ → ¬ QuaternionJacquetLanglands.FactorsThroughDet σ → ∀ f ∈ QuaternionJacquetLanglands.Res d.C σ χ, f ≠ 0 → ¬ d.Det f
def UnitaryGaloisCompatibilityAwayFromL : Prop := ∀ (d : CMQuaternionData) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) σ (χ : AutomorphicRepresentationsGL.Hecke d.K), Const d.Q.Γ σ → QuaternionJacquetLanglands.Pair σ χ →
  ¬ QuaternionJacquetLanglands.FactorsThroughDet σ → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal d.E₀) →
  ∃ r : Rep 2 (Ol l), IsRep (Gal d.K) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal d.K) (gen r) ∧ PolarisedDeformation.Pol d.F d.K (eps l) (gen r) ∧
    ∀ P hP, (l : Zb) ∉ P →
      (conjPlace d.K (d.placeUnder₈ P hP) = d.placeUnder₈ P hP → QuaternionJacquetLanglands.InSph d.C σ χ (d.placeUnder₈ P hP) → Unram d.K P r) ∧
      ∀ τ : Rp (GLv (Fin 2) (d.placeUnder₈ P hP)), conjPlace d.K (d.placeUnder₈ P hP) ≠ d.placeUnder₈ P hP → QuaternionJacquetLanglands.IsSplitPlaceComponent d.F σ χ (d.placeUnder₈ P hP) τ →
        (τ.Sph → PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι d.K P r
          ((AutomorphicTensorProduct.sat τ).map fun z : ℂ => X - Polynomial.C (((√(GaloisComparison.qq d.K P) : ℝ) : ℂ) * z)).prod) ∧
        ∀ ξ : Fin 2 → BaseChangeAndInduction.Chr (PolarisedDeformation.pt d.K P hP), (∀ a, Continuous (ξ a)) →
          supp (cl (x := PolarisedDeformation.pt d.K P hP) τ) = Finset.univ.val.map (fun a => BaseChangeAndInduction.ch (ξ a)) →
          (∀ a b, ξ a ≠ ξ b * BaseChangeAndInduction.nu _ 1) → (∃ e, 0 < e ∧ ∀ g ∈ Ine P ⊓ Gal d.K, r g ^ e = 1) ∧
            ∀ g : (PolarisedDeformation.pt d.K P hP).W, ι (gen r g).val.trace = ∑ a, WeilDeligneTheory.chQ _ (ξ a * BaseChangeAndInduction.nu _ (-1 / 2)) g
end HilbertGaloisRepresentation.A
end
end
section
open scoped NumberField
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace HilbertGaloisRepresentation.A
namespace CMQuaternionData
variable (d : CMQuaternionData)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem finrank_K (h1 : Module.finrank ℚ d.F = 1) : Module.finrank ℚ d.K = 2 := by
  have t : Module.finrank d.F d.K = 2 := d.two
  have := Module.finrank_mul_finrank ℚ d.F d.K
  rw [h1, t, one_mul] at this; exact this.symm
theorem conj_of_sq {z : ℂ} {m : ℕ} (e : z ^ 2 = (m : ℂ)) : (starRingEnd ℂ) z = z := by
  have h : (z - ((√(m : ℝ) : ℝ) : ℂ)) * (z + ((√(m : ℝ) : ℝ) : ℂ)) = 0 := by
    have : (((√(m : ℝ) : ℝ) : ℂ)) ^ 2 = (m : ℂ) := by
      exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg m)
    linear_combination e - this
  rcases mul_eq_zero.1 h with h | h
  · rw [sub_eq_zero.1 h, Complex.conj_ofReal]
  · rw [eq_neg_of_add_eq_zero_left h, map_neg, Complex.conj_ofReal]
theorem one_lt : 1 < Module.finrank ℚ d.F := by
  by_contra hc
  have h1 : Module.finrank ℚ d.F = 1 := le_antisymm (not_lt.1 hc) Module.finrank_pos
  have hK := d.finrank_K h1
  obtain ⟨m, x, hm, hx, e⟩ := d.base.rq
  let y : d.K := ⟨x, hx⟩
  have ey : y ^ 2 = (m : d.K) := Subtype.ext (by simpa [y] using e)
  obtain ⟨φ⟩ : Nonempty (d.K →+* ℂ) := inferInstance
  let S := AlgHom.equalizer φ.toRatAlgHom ((starRingEnd ℂ).comp φ).toRatAlgHom
  have hy : y ∈ S := by
    have : φ y ^ 2 = (m : ℂ) := by rw [← map_pow, ey, map_natCast]
    exact (conj_of_sq this).symm
  have hb : S ≠ ⊥ := fun hS => by
    rw [hS] at hy
    obtain ⟨q, hq⟩ := Algebra.mem_bot.1 hy
    have : q ^ 2 = (m : ℚ) := by
      apply (algebraMap ℚ d.K).injective
      rw [map_pow, show algebraMap ℚ d.K q = y from hq, ey, map_natCast]
    exact hm (Rat.isSquare_natCast_iff.1 ⟨q, by rw [← this, sq]⟩)
  have hT : Subalgebra.toSubmodule S = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have a1 : Module.finrank ℚ S ≤ Module.finrank ℚ d.K := Submodule.finrank_le (Subalgebra.toSubmodule S)
    have a2 : Module.finrank ℚ S ≠ 1 := fun h => hb (Subalgebra.eq_bot_of_finrank_one h)
    have a3 : 0 < Module.finrank ℚ S := Module.finrank_pos
    change Module.finrank ℚ S = Module.finrank ℚ d.K
    omega
  refine IsTotallyComplex.complexEmbedding_not_isReal φ (ComplexEmbedding.isReal_iff.2 ?_)
  ext a
  have : a ∈ S := by
    have : a ∈ Subalgebra.toSubmodule S := hT ▸ Submodule.mem_top
    exact this
  exact (show φ a = (starRingEnd ℂ) (φ a) from this).symm
end CMQuaternionData
end HilbertGaloisRepresentation.A
end
end
section
open scoped Classical
noncomputable section
namespace HilbertGaloisRepresentation.AlgebraicFormAveraging
open AutomorphyLiftingStatement (Ql Ol)
section av
variable {A : Type} [Group A] (B : Subgroup A) {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
def av (τ : A →* Module.End ℂ V) (θ : A →* ℂˣ) (v : V) : V :=
  ∑ᶠ c : A ⧸ B, ((θ c.out)⁻¹ : ℂˣ).val • τ c.out v
variable (τ : A →* Module.End ℂ V) (θ : A →* ℂˣ)
theorem cosetAverage_eq_sum (v : V) [Fintype (A ⧸ B)] : av B τ θ v = ∑ c : A ⧸ B, ((θ c.out)⁻¹ : ℂˣ).val • τ c.out v :=
  finsum_eq_sum_of_fintype _
variable [Finite (A ⧸ B)]
theorem cosetAverage_add (v w : V) : av B τ θ (v + w) = av B τ θ v + av B τ θ w := by
  cases nonempty_fintype (A ⧸ B)
  simp [cosetAverage_eq_sum, smul_add, Finset.sum_add_distrib]
theorem cosetAverage_smul (z : ℂ) (v : V) : av B τ θ (z • v) = z • av B τ θ v := by
  cases nonempty_fintype (A ⧸ B)
  simp [cosetAverage_eq_sum, Finset.smul_sum, smul_comm z]
theorem map_cosetAverage₂ (τ' : A →* Module.End ℂ W) (j : V →ₗ[ℂ] W) (hj : ∀ g v, j (τ g v) = τ' g (j v)) (v : V) :
    j (av B τ θ v) = av B τ' θ (j v) := by
  cases nonempty_fintype (A ⧸ B)
  simp [cosetAverage_eq_sum, hj]
theorem cosetAverage_mem (P : Submodule ℂ V) (hP : ∀ g, ∀ v ∈ P, τ g v ∈ P) {v : V} (hv : v ∈ P) : av B τ θ v ∈ P := by
  cases nonempty_fintype (A ⧸ B)
  rw [cosetAverage_eq_sum]
  exact P.sum_mem fun c _ => P.smul_mem _ (hP _ _ hv)
theorem average_const₃ {v : V} (h : ∀ k, τ k v = (θ k).val • v) : av B τ θ v = Nat.card (A ⧸ B) • v := by
  cases nonempty_fintype (A ⧸ B)
  rw [cosetAverage_eq_sum, Finset.sum_congr rfl fun c _ => by rw [h, smul_smul, Units.inv_mul, one_smul]]
  simp [Nat.card_eq_fintype_card]
theorem average_eq₂ (hθ : ∀ b ∈ B, θ b = 1) {v : V} (hv : ∀ b ∈ B, τ b v = v) (k : A) :
    τ k (av B τ θ v) = (θ k).val • av B τ θ v := by
  cases nonempty_fintype (A ⧸ B)
  have key : ∀ c : A ⧸ B, ∃ b ∈ B, (k • c).out = k * c.out * b := fun c => by
    refine ⟨(k * c.out)⁻¹ * (k • c).out, ?_, by group⟩
    rw [← QuotientGroup.eq]
    simp [show ((k * c.out : A) : A ⧸ B) = k • c from by
      conv_rhs => rw [← QuotientGroup.out_eq' c]
      rfl]
  have F : ∀ c : A ⧸ B, ((θ (k • c).out)⁻¹ : ℂˣ).val • τ (k • c).out v =
      ((θ k)⁻¹ : ℂˣ).val • ((θ c.out)⁻¹ : ℂˣ).val • τ k (τ c.out v) := fun c => by
    obtain ⟨b, hb, e⟩ := key c
    rw [e, map_mul τ, map_mul τ, Module.End.mul_apply, Module.End.mul_apply, hv b hb, map_mul θ, map_mul θ, hθ b hb,
      mul_one, mul_inv, Units.val_mul, mul_smul]
  conv_rhs => rw [cosetAverage_eq_sum, ← Equiv.sum_comp (MulAction.toPerm k)]
  rw [cosetAverage_eq_sum]
  simp only [MulAction.toPerm_apply, F, map_sum, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
def thetaFrobeniusValues {n : ℕ} (c : A →* Multiplicative (ZMod n)) (ψ : AddChar (ZMod n) ℂ) : A →* ℂˣ := ψ.toMonoidHom.toHomUnits.comp c
theorem orth {n : ℕ} [NeZero n] (c : A →* Multiplicative (ZMod n)) (hB : ∀ a, a ∈ B ↔ c a = 1) {v : V}
    (hv : ∀ b ∈ B, τ b v = v) : ∑ ψ : AddChar (ZMod n) ℂ, av B τ (thetaFrobeniusValues c ψ) v = (n : ℂ) • v := by
  cases nonempty_fintype (A ⧸ B)
  simp only [cosetAverage_eq_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have e : ∀ a : A, ∑ ψ : AddChar (ZMod n) ℂ, ((thetaFrobeniusValues c ψ a)⁻¹ : ℂˣ).val = if a ∈ B then (n : ℂ) else 0 := fun a => by
    have : ∀ ψ : AddChar (ZMod n) ℂ, ((thetaFrobeniusValues c ψ a)⁻¹ : ℂˣ).val = ψ (-(Multiplicative.toAdd (c a))) := fun ψ => by
      rw [AddChar.map_neg_eq_inv]; simp [thetaFrobeniusValues, MonoidHom.toHomUnits]
    simp only [this, AddChar.sum_apply_eq_ite, hB, neg_eq_zero, ZMod.card]
    congr 1
  have h : ∀ b : A ⧸ B, b.out ∈ B ↔ b = ((1 : A) : A ⧸ B) := fun b => by
    conv_rhs => rw [← QuotientGroup.out_eq' b]
    rw [QuotientGroup.eq]; simp
  simp only [e]
  rw [Finset.sum_eq_single ((1 : A) : A ⧸ B)]
  · have := (h ((1 : A) : A ⧸ B)).2 rfl
    rw [if_pos this, hv _ this]
  · intro b _ hb
    rw [if_neg (fun e => hb ((h b).1 e)), zero_smul]
  · simp
end av
section free
variable {Γ : Type} [Group Γ] (Δ U₁ U' : Subgroup Γ)
def dc : Setoid Γ where
  r x y := ∃ δ ∈ Δ, ∃ u ∈ U₁, y = δ * x * u
  iseqv := ⟨fun x => ⟨1, Δ.one_mem, 1, U₁.one_mem, by simp⟩,
    fun ⟨δ, h, u, k, e⟩ => ⟨δ⁻¹, Δ.inv_mem h, u⁻¹, U₁.inv_mem k, by rw [e]; group⟩,
    fun ⟨δ, h, u, k, e⟩ ⟨δ', h', u', k', e'⟩ => ⟨δ' * δ, Δ.mul_mem h' h, u * u', U₁.mul_mem k k', by rw [e', e]; group⟩⟩
def rp (x : Γ) : Γ := (Quotient.mk (dc Δ U₁) x).out
theorem exists_eq_mul_doubleCosetRep_mul (x : Γ) : ∃ δ ∈ Δ, ∃ u ∈ U₁, x = δ * rp Δ U₁ x * u := Quotient.mk_out (s := dc Δ U₁) x
theorem doubleCosetRep_mul_mul {x δ u : Γ} (h : δ ∈ Δ) (k : u ∈ U₁) : rp Δ U₁ (δ * x * u) = rp Δ U₁ x :=
  congrArg Quotient.out (Quotient.sound (s := dc Δ U₁) ((dc Δ U₁).symm ⟨δ, h, u, k, rfl⟩))
def sec : Set Γ := {x | ∃ δ ∈ Δ, ∃ u ∈ U', x = δ * rp Δ U₁ x * u}
theorem free_sec (hU : U' ≤ U₁) (fr : ∀ c, ∀ u ∈ U₁, c * u * c⁻¹ ∈ Δ → u = 1) {f : Γ → ℂ} (hf : f ∈ QuaternionJacquetLanglands.FormsOfLevel₃ Δ ℂ U₁)
    [Finite (U₁ ⧸ U'.subgroupOf U₁)] : ∃ h ∈ QuaternionJacquetLanglands.FormsOfLevel₃ Δ ℂ U', (∀ x, h x = 0 ∨ h x = f x) ∧
      av (U'.subgroupOf U₁) ((UnitarySimilitudeShimura.rt Γ).comp U₁.subtype) 1 h = f := by
  cases nonempty_fintype (U₁ ⧸ U'.subgroupOf U₁)
  have sl : ∀ x, ∀ δ ∈ Δ, (δ * x ∈ sec Δ U₁ U' ↔ x ∈ sec Δ U₁ U') := fun x δ h => by
    have e : ∀ y, rp Δ U₁ (δ * y) = rp Δ U₁ y := fun y => by simpa using doubleCosetRep_mul_mul Δ U₁ (x := y) h U₁.one_mem
    constructor
    · rintro ⟨a, ha, u, hu, e'⟩
      rw [e] at e'
      exact ⟨δ⁻¹ * a, Δ.mul_mem (Δ.inv_mem h) ha, u, hu, by rw [mul_assoc, mul_assoc, ← mul_assoc a, ← e']; group⟩
    · rintro ⟨a, ha, u, hu, e'⟩
      exact ⟨δ * a, Δ.mul_mem h ha, u, hu, by rw [e]; conv_lhs => rw [e']
                                              group⟩
  have sr : ∀ x, ∀ k ∈ U', (x * k ∈ sec Δ U₁ U' ↔ x ∈ sec Δ U₁ U') := fun x k h => by
    have e : ∀ y, rp Δ U₁ (y * k) = rp Δ U₁ y := fun y => by simpa using doubleCosetRep_mul_mul Δ U₁ (x := y) Δ.one_mem (hU h)
    constructor
    · rintro ⟨a, ha, u, hu, e'⟩
      rw [e] at e'
      exact ⟨a, ha, u * k⁻¹, U'.mul_mem hu (U'.inv_mem h), by rw [← mul_assoc, ← e']; group⟩
    · rintro ⟨a, ha, u, hu, e'⟩
      exact ⟨a, ha, u * k, U'.mul_mem hu h, by rw [e]; conv_lhs => rw [e']
                                               group⟩
  refine ⟨(sec Δ U₁ U').indicator f, ⟨fun δ h x => ?_, fun k h x => ?_⟩, fun x => ?_, ?_⟩
  · simp only [Set.indicator, sl x δ h, hf.1 δ h x]
  · simp only [Set.indicator, sr x k h, hf.2 k (hU h) x]
  · by_cases h : x ∈ sec Δ U₁ U' <;> simp [h]
  funext x
  obtain ⟨δ₀, hδ, u₀, hu₀, e⟩ := exists_eq_mul_doubleCosetRep_mul Δ U₁ x
  have key : ∀ t : U₁, x * t ∈ sec Δ U₁ U' ↔ ((t : U₁) : U₁ ⧸ U'.subgroupOf U₁) = ((⟨u₀, hu₀⟩⁻¹ : U₁) : U₁ ⧸ _) := fun t => by
    have e2 : rp Δ U₁ (x * t) = rp Δ U₁ x := by simpa using doubleCosetRep_mul_mul Δ U₁ (x := x) Δ.one_mem t.2
    rw [eq_comm, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    simp only [inv_inv, Subgroup.coe_mul]
    constructor
    · rintro ⟨a, ha, b, hb, e'⟩
      rw [e2] at e'
      have := fr (rp Δ U₁ x) (u₀ * t * b⁻¹) (U₁.mul_mem (U₁.mul_mem hu₀ t.2) (U₁.inv_mem (hU hb))) (by
        have : rp Δ U₁ x * (u₀ * t * b⁻¹) * (rp Δ U₁ x)⁻¹ = δ₀⁻¹ * a := by
          have e3 : δ₀ * rp Δ U₁ x * u₀ * t = a * rp Δ U₁ x * b := by rw [← e, e']
          calc _ = δ₀⁻¹ * (δ₀ * rp Δ U₁ x * u₀ * t) * b⁻¹ * (rp Δ U₁ x)⁻¹ := by group
            _ = _ := by rw [e3]; group
        rw [this]; exact Δ.mul_mem (Δ.inv_mem hδ) ha)
      rwa [show u₀ * t = b from by rw [mul_inv_eq_one.1 this]]
    · intro h
      exact ⟨δ₀, hδ, _, h, by rw [e2]; conv_lhs => rw [e]
                              group⟩
  rw [cosetAverage_eq_sum]
  have t : ∀ c : U₁ ⧸ U'.subgroupOf U₁, (((1 : U₁ →* ℂˣ) c.out)⁻¹ : ℂˣ).val • ((UnitarySimilitudeShimura.rt Γ).comp U₁.subtype) c.out
      ((sec Δ U₁ U').indicator f) = fun y => (sec Δ U₁ U').indicator f (y * c.out) := fun c => by
    funext y
    simp [UnitarySimilitudeShimura.rt, LinearMap.funLeft]
  simp only [t, Finset.sum_apply]
  rw [Finset.sum_eq_single ((⟨u₀, hu₀⟩⁻¹ : U₁) : U₁ ⧸ U'.subgroupOf U₁)]
  · have : ∀ c : U₁ ⧸ U'.subgroupOf U₁, ((c.out : U₁) : U₁ ⧸ _) = c := fun c => QuotientGroup.out_eq' c
    rw [Set.indicator_of_mem ((key _).2 (this _)), hf.2 _ (SetLike.coe_mem _)]
  · intro c _ hc
    exact Set.indicator_of_notMem (fun h => hc (((QuotientGroup.out_eq' c).symm).trans ((key _).1 h))) _
  · simp
end free
section smooth
variable {H Γ : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group Γ]
theorem ex_y (i : H →* Γ) (σ : AutomorphicComparison.Rp H) (sm : SymplecticTransfer.Smooth σ.π) (J B₀ : Subgroup H) (Jc : IsCompact (J : Set H))
    (θ : J →* ℂˣ) (Bo : IsOpen (B₀ : Set H)) (hB : ∀ b : J, b.1 ∈ B₀ → θ b = 1) (x : Submodule ℂ (Γ → ℂ))
    (hI : QuaternionJacquetLanglands.IsIsotypic₂ i x σ) {g : Γ → ℂ} (hg : g ∈ x) (g0 : g ≠ 0) (hk : ∀ k : J, SymplecticTransfer.rt (i k) g = (θ k).val • g) :
    ∃ y : σ.Y, y ≠ 0 ∧ ∀ k : J, σ.π k y = (θ k).val • y := by
  by_contra hc
  push Not at hc
  let τ₁ : J →* Module.End ℂ σ.Y := σ.π.comp J.subtype
  let τ₂ : J →* Module.End ℂ (Γ → ℂ) := ((UnitarySimilitudeShimura.rt Γ).comp i).comp J.subtype
  have fin : ∀ J' : Subgroup H, IsOpen (J' : Set H) → Finite (J ⧸ J'.subgroupOf J) := fun J' h => by
    have := isCompact_iff_compactSpace.1 Jc
    exact Subgroup.quotient_finite_of_isOpen _ (h.preimage continuous_subtype_val)
  have P : ∃ W : Subgroup H, IsOpen (W : Set H) ∧ ∀ J' : Subgroup H, IsOpen (J' : Set H) → J' ≤ W → J' ≤ B₀ →
      av (J'.subgroupOf J) τ₂ θ g = 0 := by
    refine Submodule.span_induction (p := fun f _ => ∃ W : Subgroup H, IsOpen (W : Set H) ∧ ∀ J' : Subgroup H,
      IsOpen (J' : Set H) → J' ≤ W → J' ≤ B₀ → av (J'.subgroupOf J) τ₂ θ f = 0) ?_ ?_ ?_ ?_ (hI hg)
    · rintro _ ⟨j, -, hj, y, rfl⟩
      let W : Subgroup H := { carrier := {h | σ.π h y = y}, one_mem' := by simp,
                              mul_mem' := fun {a b} ha hb => by simp_all,
                              inv_mem' := fun {a} ha => by
                                have : σ.π a⁻¹ (σ.π a y) = y := by
                                  rw [← Module.End.mul_apply, ← map_mul]; simp
                                change σ.π a y = y at ha
                                change σ.π a⁻¹ y = y
                                rwa [ha] at this }
      refine ⟨W, sm y, fun J' ho hW hB' => ?_⟩
      have := fin J' ho
      have e := average_eq₂ (J'.subgroupOf J) τ₁ θ (fun b hb => hB b (hB' hb)) (v := y) (fun b hb => hW hb)
      have z : av (J'.subgroupOf J) τ₁ θ y = 0 := by
        by_contra h
        obtain ⟨k, hk'⟩ := hc _ h
        exact hk' (e k)
      rw [← show j y = j y from rfl, ← map_cosetAverage₂ (J'.subgroupOf J) τ₁ θ τ₂ j (fun g v => hj _ _), z, map_zero]
    · exact ⟨⊤, isOpen_univ, fun J' ho _ _ => by
        have := fin J' ho
        simpa using cosetAverage_smul (J'.subgroupOf J) τ₂ θ 0 (0 : Γ → ℂ)⟩
    · rintro a b _ _ ⟨W, hW, h⟩ ⟨W', hW', h'⟩
      refine ⟨W ⊓ W', hW.inter hW', fun J' ho hl hB' => ?_⟩
      have := fin J' ho
      rw [cosetAverage_add, h J' ho (hl.trans inf_le_left) hB', h' J' ho (hl.trans inf_le_right) hB', add_zero]
    · rintro z a _ ⟨W, hW, h⟩
      refine ⟨W, hW, fun J' ho hl hB' => ?_⟩
      have := fin J' ho
      rw [cosetAverage_smul, h J' ho hl hB', smul_zero]
  obtain ⟨W, hW, h⟩ := P
  have ho : IsOpen ((W ⊓ B₀ : Subgroup H) : Set H) := hW.inter Bo
  have := fin _ ho
  have := h _ ho inf_le_left inf_le_right
  rw [average_const₃ _ _ _ (fun k => hk k)] at this
  exact g0 ((smul_eq_zero.1 this).resolve_left (Nat.card_pos.ne'))
end smooth
section norm
variable {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) {Γ : Type} [Group Γ]
theorem bd_ex {Δ K : Subgroup Γ} (Y : Finset Γ) (hY : ∀ g, ∃ δ ∈ Δ, ∃ y ∈ Y, ∃ u ∈ K, g = δ * y * u) {f : Γ → ℂ}
    (hf : f ∈ QuaternionJacquetLanglands.FormsOfLevel₃ Δ ℂ K) (f0 : f ≠ 0) : ∃ x₀, f x₀ ≠ 0 ∧ ∀ x, ‖ι.symm (f x)‖ ≤ ‖ι.symm (f x₀)‖ := by
  have ne : Y.Nonempty := by
    obtain ⟨_, _, y, h, _⟩ := hY 1
    exact ⟨y, h⟩
  obtain ⟨y₀, -, h⟩ := Y.exists_max_image (fun y => ‖ι.symm (f y)‖) ne
  have all : ∀ x, ‖ι.symm (f x)‖ ≤ ‖ι.symm (f y₀)‖ := fun x => by
    obtain ⟨δ, hδ, y, hy, u, hu, rfl⟩ := hY x
    rw [hf.2 u hu, hf.1 δ hδ]
    exact h y hy
  refine ⟨y₀, fun e => f0 (funext fun x => ?_), all⟩
  have := all x
  rw [e, map_zero, norm_zero] at this
  simpa using this
theorem hecke_bd {H : Type} [Group H] (K : Subgroup H) (i : H →* Γ) (φ : H → ℤ) {f : Γ → ℂ} {r : ℝ}
    (h : ∀ x, ‖ι.symm (f x)‖ ≤ r) (x : Γ) : ‖ι.symm (UnitarySimilitudeShimura.hk K ((UnitarySimilitudeShimura.rt Γ).comp i) φ f x)‖ ≤ r := by
  unfold UnitarySimilitudeShimura.hk
  have key := finsum_induction (f := fun δ : H ⧸ K => φ δ.out • ((UnitarySimilitudeShimura.rt Γ).comp i) δ.out)
    (fun D : Module.End ℂ (Γ → ℂ) => ∀ (f : Γ → ℂ) (r : ℝ), (∀ x, ‖ι.symm (f x)‖ ≤ r) → ∀ x, ‖ι.symm (D f x)‖ ≤ r) ?_ ?_ ?_
  · exact key f r h x
  · intro f r h x
    simpa using (norm_nonneg _).trans (h 1)
  · intro a b ha hb f r h x
    simp only [LinearMap.add_apply, Pi.add_apply, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha f r h x) (hb f r h x))
  · intro c f r h x
    have e : ∀ n : ℤ, ‖(n : Ql l)‖ ≤ 1 := fun n => IsUltrametricDist.norm_intCast_le_one _ n
    have : (((φ c.out • ((UnitarySimilitudeShimura.rt Γ).comp i) c.out) : Module.End ℂ (Γ → ℂ)) f x) = (φ c.out : ℂ) * f (x * i c.out) := by
      simp [UnitarySimilitudeShimura.rt, LinearMap.funLeft]
    rw [this, map_mul, norm_mul, map_intCast]
    exact (mul_le_of_le_one_left (norm_nonneg _) (e _)).trans (h _)
end norm
end HilbertGaloisRepresentation.AlgebraicFormAveraging
end
end
section
open scoped Classical
open scoped Classical NumberField
open IsDedekindDomain NumberField Polynomial AutomorphyLiftingStatement DefiniteUnitaryGroup
open QuaternionJacquetLanglands (FormsOfLevel₃ pw IsSplitPlaceEmbedding)
open UnitarySimilitudeShimura (GLw KOs HeckeIndicator₂ EigV hk qw hpoly SplitE)
open HilbertGaloisRepresentation.A
noncomputable section
namespace HilbertGaloisRepresentation.AlgebraicFormAveraging
section dec
variable {Γ : Type} [Group Γ] (Δ U₁ U' : Subgroup Γ)
def avL {A V : Type} [Group A] (B : Subgroup A) [Finite (A ⧸ B)] [AddCommGroup V] [Module ℂ V]
    (τ : A →* Module.End ℂ V) (θ : A →* ℂˣ) : V →ₗ[ℂ] V where
  toFun := av B τ θ
  map_add' := cosetAverage_add B τ θ
  map_smul' := cosetAverage_smul B τ θ
abbrev tu : U₁ →* Module.End ℂ (Γ → ℂ) := (UnitarySimilitudeShimura.rt Γ).comp U₁.subtype
theorem rightTranslate_eq_self_of_mem_level {K : Subgroup Γ} {f : Γ → ℂ} (h : f ∈ QuaternionJacquetLanglands.FormsOfLevel₃ Δ ℂ K) {k : Γ} (hk : k ∈ K) : UnitarySimilitudeShimura.rt Γ k f = f :=
  funext fun x => h.2 k hk x
theorem sk_bot (g : Γ) {f : Γ → ℂ} (h : f ∈ QuaternionJacquetLanglands.FormsOfLevel₃ Δ ℂ (⊥ : Subgroup Γ)) : UnitarySimilitudeShimura.rt Γ g f ∈ QuaternionJacquetLanglands.FormsOfLevel₃ Δ ℂ (⊥ : Subgroup Γ) :=
  ⟨fun γ hγ x => by simpa [UnitarySimilitudeShimura.rt, LinearMap.funLeft, mul_assoc] using h.1 γ hγ (x * g), fun k hk x => by
    rw [Subgroup.mem_bot.1 hk, mul_one]⟩
theorem cyclicChar_one {A : Type} [Group A] {n : ℕ} (c : A →* Multiplicative (ZMod n)) : thetaFrobeniusValues c 1 = 1 := by
  ext a
  simp [thetaFrobeniusValues, MonoidHom.toHomUnits]
theorem decomp [Finite (U₁ ⧸ U'.subgroupOf U₁)] (hU : U' ≤ U₁) {n : ℕ} [NeZero n] (c : U₁ →* Multiplicative (ZMod n))
    (hB : ∀ a, a ∈ U'.subgroupOf U₁ ↔ c a = 1) (X : Set (Submodule ℂ (Γ → ℂ)))
    (hX : ∀ x ∈ X, ∀ g, ∀ f ∈ x, UnitarySimilitudeShimura.rt Γ g f ∈ x) (hs : QuaternionJacquetLanglands.FormsOfLevel₃ Δ ℂ U' ≤ ⨆ x ∈ X, x ⊓ QuaternionJacquetLanglands.FormsOfLevel₃ Δ ℂ U') {h : Γ → ℂ}
    (hh : h ∈ QuaternionJacquetLanglands.FormsOfLevel₃ Δ ℂ U') : ∃ (J : Type) (_ : Fintype J) (x : J → Submodule ℂ (Γ → ℂ)) (v : J → Γ → ℂ)
      (ψ : J → AddChar (ZMod n) ℂ), (∀ j, x j ∈ X ∧ v j ∈ x j ∧ v j ∈ QuaternionJacquetLanglands.FormsOfLevel₃ Δ ℂ U' ∧ v j ≠ 0 ∧ ψ j ≠ 1 ∧
        ∀ u : U₁, UnitarySimilitudeShimura.rt Γ u (v j) = (thetaFrobeniusValues c (ψ j) u).val • v j) ∧
      av (U'.subgroupOf U₁) (tu U₁) 1 h - ∑ j, v j = (n : ℂ) • h := by
  have m : h ∈ ⨆ x : X, (x.1 ⊓ QuaternionJacquetLanglands.FormsOfLevel₃ Δ ℂ U') := by simpa only [iSup_subtype'] using hs hh
  obtain ⟨F, hF, e⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 m
  let B := U'.subgroupOf U₁
  let E : F.support × AddChar (ZMod n) ℂ → Γ → ℂ := fun p => av B (tu U₁) (thetaFrobeniusValues c p.2) (F p.1)
  have fx : ∀ (k : X), ∀ b ∈ B, tu U₁ b (F k) = F k := fun k b hb => rightTranslate_eq_self_of_mem_level Δ (hF k).2 hb
  have tr : ∀ (k : X) ψ, ∀ b ∈ B, thetaFrobeniusValues c ψ b = 1 := fun k ψ b hb => by
    simp [thetaFrobeniusValues, (hB b).1 hb]
  refine ⟨{p // p.2 ≠ 1 ∧ E p ≠ 0}, inferInstance, fun j => j.1.1.1.1, fun j => -E j.1, fun j => j.1.2, fun j => ?_, ?_⟩
  · obtain ⟨⟨k, ψ⟩, h1, h2⟩ := j
    have ee := average_eq₂ B (tu U₁) (thetaFrobeniusValues c ψ) (tr k.1 ψ) (fx k.1)
    have hk : ∀ u : U₁, UnitarySimilitudeShimura.rt Γ u (E (k, ψ)) = (thetaFrobeniusValues c ψ u).val • E (k, ψ) := ee
    have mx : E (k, ψ) ∈ k.1.1 := cosetAverage_mem B _ _ _ (fun g f hf => hX _ k.1.2 _ _ hf) (hF k.1).1
    have ml : E (k, ψ) ∈ QuaternionJacquetLanglands.FormsOfLevel₃ Δ ℂ (⊥ : Subgroup Γ) := cosetAverage_mem B _ _ _ (fun g f hf => sk_bot Δ _ hf)
      ⟨(hF k.1).2.1, by simp⟩
    refine ⟨k.1.2, neg_mem mx, Submodule.neg_mem _ (show E (k, ψ) ∈ QuaternionJacquetLanglands.FormsOfLevel₃ Δ ℂ U' from ⟨ml.1, fun u hu x => ?_⟩), neg_ne_zero.2 h2, h1,
      fun u => by simp only [map_neg, hk, smul_neg]⟩
    have := congrFun (hk ⟨u, hU hu⟩) x
    rw [show thetaFrobeniusValues c ψ ⟨u, hU hu⟩ = 1 from tr k.1 ψ _ hu] at this
    simpa [UnitarySimilitudeShimura.rt, LinearMap.funLeft] using this
  · have hsum : h = ∑ k : F.support, F k := by
      rw [← e, Finsupp.sum, Finset.sum_coe_sort F.support (fun k => F k)]
    have s1 : ∑ j : {p // p.2 ≠ 1 ∧ E p ≠ 0}, E j.1 = ∑ p : F.support × AddChar (ZMod n) ℂ, if p.2 ≠ 1 then E p else 0 := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun p => p.2 ≠ 1 ∧ E p ≠ 0) (by simp) E, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases a : p.2 ≠ 1 <;> by_cases b : E p = 0 <;> simp [a, b]
    have s2 : ∀ k : F.support, ∑ ψ : AddChar (ZMod n) ℂ, E (k, ψ) =
        E (k, 1) + ∑ ψ : AddChar (ZMod n) ℂ, if ψ ≠ 1 then E (k, ψ) else 0 := fun k => by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 1)]
      congr 1
      rw [← Finset.add_sum_erase Finset.univ (fun ψ => if ψ ≠ 1 then E (k, ψ) else 0) (Finset.mem_univ 1)]
      simp only [ne_eq, not_true_eq_false, if_false, zero_add]
      exact Finset.sum_congr rfl fun ψ hψ => by simp [(Finset.mem_erase.1 hψ).1]
    have s3 : ∀ k : F.support, ∑ ψ : AddChar (ZMod n) ℂ, E (k, ψ) = (n : ℂ) • F k := fun k =>
      orth B (tu U₁) c hB (fx k.1)
    have s4 : av B (tu U₁) 1 h = ∑ k : F.support, E (k, 1) := by
      conv_lhs => rw [hsum]
      simp only [E, cyclicChar_one]
      exact map_sum (avL B (tu U₁) 1) _ _
    rw [Finset.sum_neg_distrib, sub_neg_eq_add, s1, Fintype.sum_prod_type, show av (U'.subgroupOf U₁) (tu U₁) 1 h = _ from s4,
      ← Finset.sum_add_distrib]
    simp only [← s2, s3]
    rw [← Finset.smul_sum, ← hsum]
end dec
section lev
variable {Γ H : Type} [Group Γ] [Group H] (p : Γ →* H) (i : H →* Γ) (U : Subgroup Γ)
def ModifiedLevelSubgroup (pi : ∀ h, p (i h) = h) (cm : ∀ h g, p g = 1 → Commute (i h) g) (W : Subgroup H) : Subgroup Γ where
  carrier := {u | p u ∈ W ∧ (i (p u))⁻¹ * u ∈ U}
  one_mem' := by simp [W.one_mem, U.one_mem]
  mul_mem' := fun {u v} hu hv => by
    refine ⟨by simpa using W.mul_mem hu.1 hv.1, ?_⟩
    have h0 : p ((i (p u))⁻¹ * u) = 1 := by simp [pi]
    have c := (cm (p v)⁻¹ _ h0).eq
    rw [map_inv] at c
    have e : (i (p (u * v)))⁻¹ * (u * v) = (i (p u))⁻¹ * u * ((i (p v))⁻¹ * v) := by
      calc (i (p (u * v)))⁻¹ * (u * v) = (i (p v))⁻¹ * ((i (p u))⁻¹ * u) * v := by simp [map_mul, mul_assoc]
        _ = _ := by rw [c, mul_assoc]
    rw [e]
    exact U.mul_mem hu.2 hv.2
  inv_mem' := fun {u} hu => by
    refine ⟨by simpa using W.inv_mem hu.1, ?_⟩
    have h0 : p (((i (p u))⁻¹ * u)⁻¹) = 1 := by simp [pi]
    have c := (cm (p u) _ h0).eq
    have e : (i (p u⁻¹))⁻¹ * u⁻¹ = ((i (p u))⁻¹ * u)⁻¹ := by
      calc (i (p u⁻¹))⁻¹ * u⁻¹ = i (p u) * ((i (p u))⁻¹ * u)⁻¹ * (i (p u))⁻¹ := by simp [map_inv, mul_assoc]
        _ = _ := by rw [c]; group
    rw [e]
    exact U.inv_mem hu.2
variable {p i} (pi : ∀ h, p (i h) = h) (cm : ∀ h g, p g = 1 → Commute (i h) g) {U} {W W' : Subgroup H}
theorem mem_modifiedLevelSubgroup {u : Γ} : u ∈ ModifiedLevelSubgroup p i U pi cm W ↔ p u ∈ W ∧ (i (p u))⁻¹ * u ∈ U := Iff.rfl
theorem apply_mem_Dg_of_mem {k : H} (h : k ∈ W) : i k ∈ ModifiedLevelSubgroup p i U pi cm W := by
  rw [mem_modifiedLevelSubgroup, pi]; simp [h, U.one_mem]
theorem mem_Dg_of_map_eq_one {u : Γ} (h : p u = 1) (hU : u ∈ U) : u ∈ ModifiedLevelSubgroup p i U pi cm W := by
  rw [mem_modifiedLevelSubgroup, h]; simp [W.one_mem, hU]
theorem Dg_le_Dg_of_le (h : W ≤ W') : ModifiedLevelSubgroup p i U pi cm W ≤ ModifiedLevelSubgroup p i U pi cm W' := fun _ hu => ⟨h hu.1, hu.2⟩
theorem modifiedLevelSubgroup_le (h : ∀ k ∈ W, i k ∈ U) : ModifiedLevelSubgroup p i U pi cm W ≤ U := fun u hu => by
  have := U.mul_mem (h _ hu.1) hu.2
  simpa using this
variable [TopologicalSpace Γ] [TopologicalSpace H] [IsTopologicalGroup Γ]
theorem isOpen_Dg (cp : Continuous p) (ci : Continuous i) (ho : IsOpen (U : Set Γ)) (hW : IsOpen (W : Set H)) :
    IsOpen (ModifiedLevelSubgroup p i U pi cm W : Set Γ) :=
  (hW.preimage cp).inter (ho.preimage (((ci.comp cp).inv).mul continuous_id))
theorem isCompact_Dg (hc : IsCompact (U : Set Γ)) (ho : IsOpen (ModifiedLevelSubgroup p i U pi cm W : Set Γ)) (h : ∀ k ∈ W, i k ∈ U) :
    IsCompact (ModifiedLevelSubgroup p i U pi cm W : Set Γ) :=
  hc.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ ho) (modifiedLevelSubgroup_le pi cm h)
end lev
open HilbertGaloisRepresentation.A

theorem hp_coeff {q : ℕ} {t : ℕ → ℂ} {a : Fin 2 → ℂ} (h : hpoly 2 q t = ∏ i, (X - C (a i))) :
    t 1 = a 0 + a 1 ∧ (q : ℂ) * t 2 = a 0 * a 1 := by
  have e : ∏ i, (X - C (a i)) = monomial 2 (1 : ℂ) + monomial 1 (-(a 0 + a 1)) + monomial 0 (a 0 * a 1) := by
    rw [Fin.prod_univ_two, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
    simp only [map_one, map_neg, map_add, map_mul, pow_one, pow_zero, mul_one, one_mul]
    ring
  rw [e, hpoly] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  have h0 := congrArg (coeff · 0) h
  have h1 := congrArg (coeff · 1) h
  simp [coeff_monomial] at h0 h1
  exact ⟨by linear_combination -h1, by linear_combination h0⟩

theorem residueCard_ne_zero₅ {E : Type} [Field E] [NumberField E] (w : Pl E) : qw w ≠ 0 := by
  have h := (Ideal.absNorm_eq_zero_iff (I := w.asIdeal)).not.2 w.ne_bot
  rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply] at h
theorem splitE_ne {d : CMQuaternionData} {w : Pl d.K} (h : SplitE d.E₀ w) : conjPlace d.K w ≠ w := by
  obtain ⟨x, hx, -, hx'⟩ := h
  intro e; rw [e] at hx'; exact hx' hx

variable {d : CMQuaternionData} (kit : AdelicUnitaryGroupFacts d)
def splitPlaceEmbedding₃ (w : Pl d.K) : GLw w 2 →* d.Γ := if h : conjPlace d.K w ≠ w then (kit.inc w h).choose else 1
theorem splitPlace_embedding_spec_unique {w : Pl d.K} (h : conjPlace d.K w ≠ w) : IsSplitPlaceEmbedding d.C w (splitPlaceEmbedding₃ kit w) ∧ ∀ i', IsSplitPlaceEmbedding d.C w i' → i' = splitPlaceEmbedding₃ kit w := by
  have := (kit.inc w h).choose_spec
  rw [splitPlaceEmbedding₃, dif_pos h]; exact ⟨this.1, this.2.2.2.2.1⟩
variable (R : Finset (Pl d.K))
abbrev SplitHeckeIndex : Type := {p : Pl d.K × Fin 2 // p.1 ∉ R ∧ SplitE d.E₀ p.1}
def TT (p : SplitHeckeIndex R) : Module.End ℂ (d.Γ → ℂ) := hk (KOs p.1.1 2) (d.ρ (splitPlaceEmbedding₃ kit p.1.1)) (HeckeIndicator₂ p.1.1 2 ((p.1.2 : ℕ) + 1))
theorem TT_eig {g : d.Γ → ℂ} {β : Fin 2 → ℂ} (p : SplitHeckeIndex R) (h : EigV p.1.1 2 (d.ρ (splitPlaceEmbedding₃ kit p.1.1)) g β)
    (z : Pl d.K × Fin 2 → ℂ) (h0 : z (p.1.1, 0) = β 0 + β 1) (h1 : (qw p.1.1 : ℂ) * z (p.1.1, 1) = β 0 * β 1) :
    TT kit R p g = z p.1 • g := by
  obtain ⟨⟨w, k⟩, hw⟩ := p
  obtain ⟨-, t, ht, hp⟩ := h
  obtain ⟨e1, e2⟩ := hp_coeff hp
  fin_cases k
  · simpa [TT, e1, ← h0] using ht 1 (by norm_num)
  · have q0 : (qw w : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (residueCard_ne_zero₅ w)
    have : t 2 = z (w, 1) := mul_left_cancel₀ q0 (e2.trans h1.symm)
    simpa [TT, this] using ht 2 (by norm_num)
variable {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ)
theorem central_heckeOperator (p : SplitHeckeIndex R) : UnitarySimilitudeShimura.Cl.HasOperatorNormLe₂ ι 1 ((TT kit R p).compLeft Unit) := fun f r hf x y => by
  show ‖ι.symm (TT kit R p (f x) y)‖ ≤ 1 * r
  rw [one_mul]; exact hecke_bd ι _ (splitPlaceEmbedding₃ kit p.1.1) _ (fun y => hf x y) y
theorem eig_b {g : d.Γ → ℂ} {β : Pl d.K → Fin 2 → ℂ} {r : ℝ} (hb : ∀ x, ‖ι.symm (g x)‖ ≤ r) (g0 : g ≠ 0)
    (he : ∀ w, w ∉ R → SplitE d.E₀ w → EigV w 2 (d.ρ (splitPlaceEmbedding₃ kit w)) g (β w)) :
    ∃ b : Pl d.K × Fin 2 → Ol l, Vals d ι R β b ∧ ∀ p : SplitHeckeIndex R, TT kit R p g = ι (b p.1) • g := by
  let zc : Pl d.K × Fin 2 → ℂ := fun q => if q.2 = 0 then β q.1 0 + β q.1 1 else β q.1 0 * β q.1 1 / qw q.1
  have key : ∀ p : Pl d.K × Fin 2, ∃ z : Ol l, ∀ hp : p.1 ∉ R ∧ SplitE d.E₀ p.1, ι z = zc p ∧
      TT kit R ⟨p, hp⟩ g = ι z • g := fun p => by
    by_cases hp : p.1 ∉ R ∧ SplitE d.E₀ p.1
    · have q0 : (qw p.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (residueCard_ne_zero₅ p.1)
      have e := TT_eig kit R ⟨p, hp⟩ (he _ hp.1 hp.2) zc (by simp [zc]) (by simp [zc]; field_simp)
      have hi := UnitarySimilitudeShimura.Cl.int_eig (ι := ι) (central_heckeOperator kit R ι ⟨p, hp⟩) (f := fun _ : Unit => g) (r := r) (fun _ y => hb y)
        (fun h => g0 (congrFun h ())) (t := zc p) (by funext u; simp [e])
      exact ⟨⟨ι.symm (zc p), hi⟩, fun _ => by simp [e]⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose b hb using key
  refine ⟨b, fun w hw hs => ⟨?_, ?_⟩, fun p => (hb p.1 p.2).2⟩
  · rw [(hb (w, 0) ⟨hw, hs⟩).1]; simp [zc]
  · have q0 : (qw w : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (residueCard_ne_zero₅ w)
    rw [(hb (w, 1) ⟨hw, hs⟩).1]; simp [zc]; field_simp
theorem cong_of {J : Type} [Fintype J] {f : d.Γ → ℂ} {a : Pl d.K × Fin 2 → Ol l}
    (hf : ∀ p : SplitHeckeIndex R, TT kit R p f = ι (a p.1) • f) {x₀ : d.Γ} (f1 : f x₀ = 1) (m : ℕ) (v : J → d.Γ → ℂ)
    (b : J → Pl d.K × Fin 2 → Ol l) (hv : ∀ j (p : SplitHeckeIndex R), TT kit R p (v j) = ι (b j p.1) • v j) {h : d.Γ → ℂ}
    (hb : ∀ x, ‖ι.symm (h x)‖ ≤ 1) (e : f - ∑ j, v j = ((l : ℂ) ^ m) • h) (β : J → Pl d.K → Fin 2 → ℂ)
    (hβ : ∀ j, Vals d ι R (β j) (b j)) : Cong d ι m R a β := by
  refine ⟨b, hβ, fun Q hQ => UnitarySimilitudeShimura.Cl.cong (X := Unit) (fun p => (TT kit R p).compLeft Unit) (central_heckeOperator kit R ι)
    (f := fun _ => f) (α := fun p => a p.1) (fun p => by funext u; simp [hf p]) (x := ()) (y := x₀) m
    (fun j _ => v j) (fun j p => b j p.1) (fun j p => by funext u; simp [hv j p]) (by simp [f1]) ?_ Q hQ⟩
  intro u y
  have := congrFun e y
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  simp only [Pi.sub_apply, Finset.sum_apply, f1, map_one, norm_one, mul_one, this, map_mul, map_pow, map_natCast,
    norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb y)
end HilbertGaloisRepresentation.AlgebraicFormAveraging
end
end
section
open scoped Classical NumberField
open IsDedekindDomain NumberField AutomorphyLiftingStatement DefiniteUnitaryGroup
open QuaternionJacquetLanglands (pw IsSplitPlaceEmbedding)
open UnitarySimilitudeShimura (GLw)
open AdelicSymplecticBasics (Fv)
open QuaternionJacquetLanglands (FormsOfLevel₃ pw IsSplitPlaceEmbedding)
open UnitarySimilitudeShimura (GLw KOs HeckeIndicator₂ EigV hk qw SplitE subgroupFixedVectors)
open HilbertGaloisRepresentation.A
noncomputable section
namespace HilbertGaloisRepresentation.AlgebraicFormAveraging
open HilbertGaloisRepresentation.A

theorem ext_char {G : Type} [CommGroup G] (S : Subgroup G) (ξ₀ : S →* ℂˣ) : ∃ ξ : G →* ℂˣ, ∀ s : S, ξ s = ξ₀ s := by
  let _ : DivisibleBy (Additive ℂˣ) ℤ := divisibleByOfSMulRightSurj _ _ fun {n} hn x => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((Additive.toMul x : ℂˣ) : ℂ) (Int.natAbs_pos.2 hn)
    have z0 : z ≠ 0 := fun e => by
      rw [e, zero_pow (Int.natAbs_pos.2 hn).ne'] at hz
      exact (Additive.toMul x).ne_zero hz.symm
    have hu : (Units.mk0 z z0) ^ n.natAbs = Additive.toMul x := Units.ext (by simpa using hz)
    rcases Int.natAbs_eq n with e | e
    · refine ⟨Additive.ofMul (Units.mk0 z z0), ?_⟩
      apply Additive.toMul.injective
      rw [toMul_zsmul, toMul_ofMul, e, zpow_natCast, hu]
    · refine ⟨Additive.ofMul (Units.mk0 z z0)⁻¹, ?_⟩
      apply Additive.toMul.injective
      rw [toMul_zsmul, toMul_ofMul, e, inv_zpow, zpow_neg, inv_inv, zpow_natCast, hu]
  obtain ⟨h, e⟩ := Module.Baer.extension_property_addMonoidHom (Module.Baer.of_divisible (Additive ℂˣ))
    (MonoidHom.toAdditive S.subtype) Subtype.val_injective (MonoidHom.toAdditive ξ₀)
  exact ⟨AddMonoidHom.toMultiplicative h, fun s => DFunLike.congr_fun e (Additive.ofMul s)⟩

variable {K : Type} [Field K] [NumberField K] {s : Pl K}
def chR (ξ : (Ew K s)ˣ →* ℂˣ) : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin 2) s) where
  Y := ℂ
  π := (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp ((Units.coeHom ℂ).comp (ξ.comp Matrix.GeneralLinearGroup.det))
theorem detCharacterRep_apply (ξ : (Ew K s)ˣ →* ℂˣ) (h : AutomorphicComparison.GLv (Fin 2) s) (y : ℂ) :
    (chR ξ).π h y = (ξ (Matrix.GeneralLinearGroup.det h) : ℂ) * y := by
  change (algebraMap ℂ (Module.End ℂ ℂ) ((ξ (Matrix.GeneralLinearGroup.det h) : ℂ))) y = _
  rw [Module.algebraMap_end_apply, smul_eq_mul]
theorem det_rad {u : AutomorphicComparison.GLv (Fin 2) s} (h : u ∈ SymplecticTransfer.unipotentRadicalGL (fun a : Fin 2 => if a ≤ 0 then (1 : ℤ) else 0) (Fv K s)) :
    Matrix.GeneralLinearGroup.det u = 1 := by
  induction h using Subgroup.closure_induction with
  | mem g hg =>
    have a := hg 0 0 (by simp)
    have b := hg 1 1 (by simp)
    have c := hg 1 0 (by simp)
    ext
    simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, a, b, c]
  | one => simp
  | mul x y _ _ hx hy => simp [hx, hy]
  | inv x _ hx => simp [hx]
theorem detCharacterRep_not_supercuspidal (ξ : (Ew K s)ˣ →* ℂˣ) : ¬ AutomorphicRepresentationsGL.SC (chR ξ) := fun ⟨_, _, h⟩ => by
  have := h 0 ⟨1, by decide⟩ (1 : ℂ)
  have sp : Submodule.span ℂ {x | ∃ u ∈ SymplecticTransfer.unipotentRadicalGL (fun a : Fin 2 => if a ≤ 0 then (1 : ℤ) else 0) (Fv K s), ∃ y' : (chR ξ).Y,
      x = (chR ξ).π u y' - y'} = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨u, hu, y', rfl⟩
    have e := detCharacterRep_apply ξ u y'
    rw [det_rad hu] at e
    simp only [map_one, Units.val_one] at e
    exact sub_eq_zero.2 (e.trans (one_mul (show ℂ from y')))
  rw [sp] at this
  exact one_ne_zero (show (1 : ℂ) = 0 from (Submodule.mem_bot ℂ).1 this)
theorem not_det {d : CMQuaternionData} {s : Pl d.K} {i : GLw s 2 →* d.Γ}
    (dt : ∀ h : GLw s 2, h.val.det = 1 → (i h).1.val.det = 1) {J : Subgroup (GLw s 2)} {n : ℕ}
    (a : J →* Multiplicative (ZMod n)) (ko : IsOpen (a.ker.map J.subtype : Set (GLw s 2)))
    (hsc : ∀ (χ : Multiplicative (ZMod n) →* ℂˣ) (σ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin 2) s)) (y : σ.Y), χ ≠ 1 → σ.Good → y ≠ 0 →
      (∀ g : J, σ.π g.1 y = (χ (a g) : ℂ) • y) → AutomorphicRepresentationsGL.SC σ) {χ : Multiplicative (ZMod n) →* ℂˣ} (hχ : χ ≠ 1)
    {g : d.Γ → ℂ} (g0 : g ≠ 0) (hg : ∀ k : J, SymplecticTransfer.rt (i k) g = (χ (a k) : ℂ) • g) : ¬ d.Det g := fun hD => by
  have triv : ∀ k : J, Matrix.GeneralLinearGroup.det k.1 = 1 → χ (a k) = 1 := fun k hk => by
    have e := hg k
    rw [hD _ (dt _ (by simpa [Matrix.GeneralLinearGroup.val_det_apply] using congrArg Units.val hk))] at e
    by_contra hne
    apply g0
    have : ((χ (a k) : ℂ) - 1) • g = 0 := by rw [sub_smul, ← e, one_smul, sub_self]
    exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 fun h => hne (Units.ext h))
  let D : J →* (Ew d.K s)ˣ := Matrix.GeneralLinearGroup.det.comp J.subtype
  have hker : D.ker ≤ (χ.comp a).ker := fun k hk => triv k hk
  let ξ₀ : D.range →* ℂˣ := (QuotientGroup.lift D.ker (χ.comp a) hker).comp
    (QuotientGroup.quotientKerEquivRange D).symm.toMonoidHom
  have h0 : ∀ k : J, ξ₀ ⟨D k, k, rfl⟩ = χ (a k) := fun k => by
    have : (QuotientGroup.quotientKerEquivRange D).symm ⟨D k, k, rfl⟩ = (k : J ⧸ D.ker) := by
      rw [MulEquiv.symm_apply_eq]; rfl
    simp only [ξ₀, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, this]
    rfl
  obtain ⟨ξ, hξ⟩ := ext_char D.range ξ₀
  have hk : ∀ k : J, ξ (Matrix.GeneralLinearGroup.det k.1) = χ (a k) := fun k => (hξ ⟨D k, k, rfl⟩).trans (h0 k)
  let S : Subgroup (AutomorphicComparison.GLv (Fin 2) s) := (ξ.comp Matrix.GeneralLinearGroup.det).ker
  have So : IsOpen (S : Set (AutomorphicComparison.GLv (Fin 2) s)) := Subgroup.isOpen_mono (H₁ := a.ker.map J.subtype) (fun x hx => by
    obtain ⟨k, hk', rfl⟩ := hx
    show ξ (Matrix.GeneralLinearGroup.det k.1) = 1
    rw [hk, hk', map_one]) ko
  refine detCharacterRep_not_supercuspidal ξ (hsc χ (chR ξ) (show (chR ξ).Y from (1 : ℂ)) hχ ⟨fun y => ?_, ⟨inferInstanceAs (Nontrivial ℂ),
    fun W _ => Ideal.eq_bot_or_top (W : Ideal ℂ)⟩⟩ (one_ne_zero : (1 : ℂ) ≠ 0) fun k => ?_)
  · by_cases y0 : y = 0
    · convert isOpen_univ (X := AutomorphicComparison.GLv (Fin 2) s) using 1
      ext h; simp [y0]
    · convert So using 1
      ext h
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, S, MonoidHom.mem_ker, MonoidHom.comp_apply]
      have := detCharacterRep_apply ξ h y
      rw [this]
      constructor
      · intro e
        exact Units.ext ((mul_eq_right₀ y0).1 e)
      · intro e; rw [e, Units.val_one]; exact one_mul (show ℂ from y)
  · rw [detCharacterRep_apply, hk]; rfl

theorem fs_out {d : CMQuaternionData} {R : Finset (Pl d.K)} {s : Pl d.K} (hsR : s ∈ R) (hcR : conjPlace d.K s ∈ R) {U U' : Subgroup d.Γ}
    (hO : Out d U R) (hU : U' ≤ U) (hk : ∀ k : d.Γ, pw d.C s k = 1 → k ∈ U → k ∈ U') : Out d U' R := by
  intro w hw i' hsw hi'
  obtain ⟨hI', hu, hk'⟩ := hO w hw i' hsw hi'
  refine ⟨hI', fun u h => hu u (hU h), fun k hk0 => hk _ ((hi' k).2 s (fun e => hw (e ▸ hsR)) fun e => hw ?_) (hk' k hk0)⟩
  rw [← AutomorphyLiftingStatement.cPl_cPl w, ← e]; exact hcR

theorem fs_free {d : CMQuaternionData} (kit : AdelicUnitaryGroupFacts d) {s : Pl d.K} {U₁ : Subgroup d.Γ} (c1 : IsCompact (U₁ : Set d.Γ))
    {J : Subgroup (GLw s 2)} (Jt : ∀ g ∈ J, IsOfFinOrder g → g = 1) (hJ : ∀ u ∈ U₁, pw d.C s u ∈ J)
    (dl : ∀ δ ∈ d.Δ, pw d.C s δ = 1 → δ = 1) : ∀ c, ∀ u ∈ U₁, c * u * c⁻¹ ∈ d.Δ → u = 1 := by
  intro c u hu hc
  have fo : IsOfFinOrder u := by
    by_contra hn
    apply Set.infinite_range_of_injective (injective_pow_iff_not_isOfFinOrder.2 hn)
    refine (kit.fin U₁ c1 c).subset ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨U₁.pow_mem hu n, by simpa [conj_pow] using d.Δ.pow_mem hc n⟩
  have p1 : pw d.C s u = 1 := Jt _ (hJ u hu) ((pw d.C s).isOfFinOrder fo)
  have := dl _ hc (by simp [p1])
  simpa using this

theorem fs : ScLoc → SupercuspidalCongruence₂ := by
  intro hSc d l _ ι U f α R a s i m kit hE hO hV hsp hI hl hsR hcR
  have := kit.top
  have cs := splitE_ne hsp
  obtain ⟨i0, -, ci, cp, cm, uq, dt, dl⟩ := kit.inc s cs
  obtain rfl := uq i hI
  have pi : ∀ h, pw d.C s (i h) = h := fun h => (hI h).1
  obtain ⟨J, a', hJV, Jo, Jc, Jt, -, ko, hsc⟩ := hSc d.K s l Fact.out hl m (U.comap i) (hE.oc.1.preimage ci)
  let W' := a'.ker.map J.subtype
  let U₁ := ModifiedLevelSubgroup (pw d.C s) i U pi cm J
  let U' := ModifiedLevelSubgroup (pw d.C s) i U pi cm W'
  have hJW : W' ≤ J := Subgroup.map_subtype_le _
  have hle1 : ∀ k ∈ J, i k ∈ U := fun k hk => hJV hk
  have U1U : U₁ ≤ U := modifiedLevelSubgroup_le pi cm hle1
  have U'U1 : U' ≤ U₁ := Dg_le_Dg_of_le pi cm hJW
  have o1 : IsOpen (U₁ : Set d.Γ) := isOpen_Dg pi cm cp ci hE.oc.1 Jo
  have o' : IsOpen (U' : Set d.Γ) := isOpen_Dg pi cm cp ci hE.oc.1 ko
  have c1 : IsCompact (U₁ : Set d.Γ) := isCompact_Dg pi cm hE.oc.2 o1 hle1
  have c' : IsCompact (U' : Set d.Γ) := isCompact_Dg pi cm hE.oc.2 o' fun k hk => hle1 k (hJW hk)
  have fin : Finite (U₁ ⧸ U'.subgroupOf U₁) := by
    have := isCompact_iff_compactSpace.1 c1
    exact Subgroup.quotient_finite_of_isOpen _ (o'.preimage continuous_subtype_val)
  have : NeZero (l ^ m) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  let cU : U₁ →* Multiplicative (ZMod (l ^ m)) := a'.comp (((pw d.C s).comp U₁.subtype).codRestrict J fun u => u.2.1)
  have hB : ∀ u, u ∈ U'.subgroupOf U₁ ↔ cU u = 1 := fun u => by
    rw [Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨⟨k, hk, e⟩, -⟩
      have : (⟨pw d.C s u, u.2.1⟩ : J) = k := Subtype.ext e.symm
      show a' _ = 1
      rw [show (((pw d.C s).comp U₁.subtype).codRestrict J fun u => u.2.1) u = k from this]
      exact hk
    · intro h; exact ⟨⟨⟨pw d.C s u, u.2.1⟩, h, rfl⟩, u.2.2⟩
  have hcU : ∀ k : J, cU ⟨i k, apply_mem_Dg_of_mem pi cm k.2⟩ = a' k := fun k => by
    show a' _ = _; congr 1; exact Subtype.ext (pi k)
  have fr := fs_free kit c1 Jt (fun u hu => hu.1) dl
  have hOut : Out d U' R := fs_out hsR hcR hO (U'U1.trans U1U) fun k hk hU => mem_Dg_of_map_eq_one pi cm hk hU
  obtain ⟨Y, hY⟩ := kit.cls U hE.oc.1
  obtain ⟨x₀, fx0, hmax⟩ := bd_ex ι Y hY hE.mem hE.ne
  let f' := (f x₀)⁻¹ • f
  have f'1 : f' x₀ = 1 := by simp [f', fx0]
  have f'U : f' ∈ FormsOfLevel₃ d.Δ ℂ U₁ := ⟨fun γ h x => by simp [f', hE.mem.1 γ h x],
    fun k h x => by simp [f', hE.mem.2 k (U1U h) x]⟩
  have p0 : 0 < ‖ι.symm (f x₀)‖ := norm_pos_iff.2 (by simpa using fx0)
  have Tf : ∀ p : SplitHeckeIndex R, TT kit R p f' = ι (a p.1) • f' := fun p => by
    have hs := splitE_ne p.2.2
    have e := TT_eig kit R p (hE.eig _ _ p.2.2 (hO _ p.2.1 _ p.2.2 (splitPlace_embedding_spec_unique kit hs).1)) (fun q => ι (a q))
      (hV _ p.2.1 p.2.2).1 (hV _ p.2.1 p.2.2).2
    simp only [f', map_smul, e, smul_comm (ι (a p.1))]
  obtain ⟨h, hh, h01, hTr⟩ := free_sec d.Δ U₁ U' U'U1 fr f'U
  have hb : ∀ x, ‖ι.symm (h x)‖ ≤ 1 := fun x => by
    rcases h01 x with e | e
    · simp [e]
    · rw [e]
      simp only [f', Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, norm_mul, norm_inv]
      rw [inv_mul_le_iff₀ p0, mul_one]; exact hmax x
  obtain ⟨J', _, x, v, ψ, hv, heq⟩ := decomp d.Δ U₁ U' U'U1 cU hB {x | d.IsIsotypicPiece x} (fun x hx g f hf => hx.2.1 g f hf)
    (kit.span U' ⟨o', c'⟩) hh
  rw [hTr] at heq
  have hβ : ∀ j, ∃ β : Pl d.K → Fin 2 → ℂ, ∀ w, SplitE d.E₀ w → ∀ g ∈ x j,
      g ∈ subgroupFixedVectors (KOs w 2) (d.ρ (splitPlaceEmbedding₃ kit w)) → EigV w 2 (d.ρ (splitPlaceEmbedding₃ kit w)) g (β w) := fun j => by
    have : ∀ w, ∃ β : Fin 2 → ℂ, SplitE d.E₀ w → ∀ g ∈ x j,
        g ∈ subgroupFixedVectors (KOs w 2) (d.ρ (splitPlaceEmbedding₃ kit w)) → EigV w 2 (d.ρ (splitPlaceEmbedding₃ kit w)) g β := fun w => by
      by_cases hs : SplitE d.E₀ w
      · obtain ⟨β, hβ⟩ := kit.scal (x j) w (splitPlaceEmbedding₃ kit w) (hv j).1 (splitE_ne hs) (splitPlace_embedding_spec_unique kit (splitE_ne hs)).1
        exact ⟨β, fun _ => hβ⟩
      · exact ⟨0, fun h => absurd h hs⟩
    choose β hβ using this
    exact ⟨β, hβ⟩
  choose β hβ using hβ
  have fx : ∀ j w i', d.At U' i' (KOs w 2) → v j ∈ subgroupFixedVectors (KOs w 2) (d.ρ i') := fun j w i' hA =>
    (Representation.mem_invariants _ _).2 fun k => rightTranslate_eq_self_of_mem_level d.Δ (hv j).2.2.1 (hA.2.2 k.1 k.2)
  have eg : ∀ j, d.IsHeckeEigenform U' (v j) (β j) := fun j => ⟨⟨o', c'⟩, (hv j).2.2.1, (hv j).2.2.2.1, fun w i' hs hA => by
    obtain rfl := (splitPlace_embedding_spec_unique kit (splitE_ne hs)).2 i' hA.1
    exact hβ j w hs _ (hv j).2.1 (fx j w _ hA)⟩
  have hb' : ∀ j, ∃ b : Pl d.K × Fin 2 → Ol l, Vals d ι R (β j) b ∧ ∀ p : SplitHeckeIndex R, TT kit R p (v j) = ι (b p.1) • v j :=
    fun j => by
      obtain ⟨Y', hY'⟩ := kit.cls U' o'
      obtain ⟨y₀, -, hy⟩ := bd_ex ι Y' hY' (hv j).2.2.1 (hv j).2.2.2.1
      exact eig_b kit R ι hy (hv j).2.2.2.1 fun w hw hs =>
        (eg j).eig w _ hs (hOut w hw _ hs (splitPlace_embedding_spec_unique kit (splitE_ne hs)).1)
  choose b hbV hbT using hb'
  refine ⟨U', J', inferInstance, x, v, β, hOut, cong_of kit R ι Tf f'1 m v b hbT hb (by rw [heq]; push_cast; rfl) β hbV,
    fun j => ⟨(hv j).1, (hv j).2.1, eg j, ?_⟩⟩
  let χ : Multiplicative (ZMod (l ^ m)) →* ℂˣ := (ψ j).toMonoidHom.toHomUnits
  have hχ : χ ≠ 1 := fun e => (hv j).2.2.2.2.1 (by
    ext z
    have := congrArg (fun χ : Multiplicative (ZMod (l ^ m)) →* ℂˣ => (χ (Multiplicative.ofAdd z) : ℂ)) e
    simpa [χ, MonoidHom.toHomUnits] using this)
  have hk : ∀ k : J, SymplecticTransfer.rt (i k) (v j) = (χ (a' k) : ℂ) • v j := fun k => by
    have := (hv j).2.2.2.2.2 ⟨i k, apply_mem_Dg_of_mem pi cm k.2⟩
    rw [show thetaFrobeniusValues cU (ψ j) ⟨i k, apply_mem_Dg_of_mem pi cm k.2⟩ = χ (a' k) from by simp only [thetaFrobeniusValues, MonoidHom.comp_apply, hcU]; rfl] at this
    exact this
  refine ⟨not_det dt a' ko hsc hχ (hv j).2.2.2.1 hk, ?_⟩
  obtain ⟨σ, σG, σH, σI⟩ := (hv j).1.2.2 s i cs hI
  obtain ⟨y, y0, hy⟩ := ex_y i σ σG.1 J W' Jc (χ.comp a') ko (fun b hb => by
    obtain ⟨k, hk, e⟩ := hb
    obtain rfl : k = b := Subtype.ext e
    simp [MonoidHom.mem_ker.1 hk]) (x j) σI (hv j).2.1 (hv j).2.2.2.1 hk
  exact ⟨σ, hsc χ σ y hχ σG y0 hy, σH, σI⟩
end HilbertGaloisRepresentation.AlgebraicFormAveraging
namespace HilbertGaloisRepresentation.A
theorem fs : ScLoc → SupercuspidalCongruence₂ := HilbertGaloisRepresentation.AlgebraicFormAveraging.fs
end HilbertGaloisRepresentation.A
end
end
section
open scoped NumberField Classical
open NumberField Polynomial
open CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace HilbertGaloisRepresentation
def unitaryFrobeniusPolynomial {F : Fld} [NumberField F] (π : Cusp F (Fin 2)) (P : Ideal Zb) (hP : P.IsMaximal) : ℂ[X] :=
  ((AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt F P hP).v)).map fun z : ℂ => X - Polynomial.C (((√(GaloisComparison.qq F P) : ℝ) : ℂ) * z)).prod
end HilbertGaloisRepresentation
end
end
section
open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing MvPolynomial Filter Topology TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra
noncomputable section
namespace HilbertGaloisRepresentation.A.PolynomialEvaluation
variable {l : ℕ} [Fact l.Prime] {N : ℕ}
def ev (H : Set G) (ρ : Rep N (Ol l)) : MvPolynomial H (Ol l) →+* Ql l :=
  (algebraMap (Ol l) (Ql l)).comp (eval fun g : H => (ρ g).val.trace)
theorem ev_eq (H : Set G) (ρ : Rep N (Ol l)) (Q) :
    ev H ρ Q = ((eval (fun g : H => (ρ g).val.trace) Q : Ol l) : Ql l) := rfl
theorem ev_le (H : Set G) (ρ : Rep N (Ol l)) (Q) : ‖ev H ρ Q‖ ≤ 1 := UnitarySimilitudeShimura.Cl.mem_Ol.1 (Subtype.prop _)
theorem ev_X (H : Set G) (ρ : Rep N (Ol l)) (g) : ev H ρ (X g) = ((ρ g).val.trace : Ol l) := by simp [ev_eq]
theorem ev_C (H : Set G) (ρ : Rep N (Ol l)) (c) : ev H ρ (C c) = c := by simp [ev_eq]
def Rel (H : Set G) {J : Type} (ρ : J → Rep N (Ol l)) (r : Rep N (Ol l)) (c : ℝ) : Prop :=
  ∃ ε > 0, ∀ Q, (∀ j, ‖ev H (ρ j) Q‖ < ε) → ‖ev H r Q‖ ≤ c
theorem rel_of {H : Subgroup G} {J : Type} [Fintype J] {ρ : J → Rep N (Ol l)} {r : Rep N (Ol l)} {D : Set G}
    {m : ℕ} (hD : D ⊆ H) (hc : (H : Set G) ⊆ closure D) (hρ : ∀ j, IsRep H (ρ j)) (hr : IsRep H r)
    (h : ∀ Q : MvPolynomial D (Ol l), (∀ j, eval (fun g : D => (ρ j g).val.trace) Q = 0) →
      (l : Ol l) ^ m ∣ eval (fun g : D => (r g).val.trace) Q) : Rel H ρ r (‖(l : Ql l)‖ ^ m) := by
  obtain ⟨δ, d0, hδ⟩ := UnitarySimilitudeShimura.IdempotentLifting₂.bound _ _ m h
  refine ⟨δ, d0, fun Q hQ => ?_⟩
  have nb : ∀ g : (H : Set G), (𝓝[D] (g : G)).NeBot := fun g => mem_closure_iff_nhdsWithin_neBot.1 (hc g.2)
  let P : G → MvPolynomial D (Ol l) := fun g => if a : g ∈ D then X ⟨g, a⟩ else 0
  let F := Filter.pi fun g : (H : Set G) => 𝓝[D] (g : G)
  have key : ∀ x : Rep N (Ol l), IsRep H x → Tendsto (fun d : Set.Elem (H : Set G) → G =>
      ‖((eval (fun g : D => (x g).val.trace) (bind₁ (fun g : (H : Set G) => P (d g)) Q) : Ol l) : Ql l)‖) F (𝓝 ‖ev H x Q‖) :=
    fun x hx => by
    simp only [UnitarySimilitudeShimura.IdempotentLifting₂.eval_bind, ev_eq]
    refine (UnitarySimilitudeShimura.IdempotentLifting₂.tend (fun g => Tendsto.comp (g := fun d =>
      ((eval (fun g : D => (x g).val.trace) (P d) : Ol l) : Ql l)) ?_ (tendsto_eval_pi _ g)) Q).norm
    have : ContinuousOn (fun g => (((x g).val.trace : Ol l) : Ql l)) H := by
      simp only [← gen_tr]
      exact (continuous_id.matrix_trace).comp_continuousOn hx.2
    exact Tendsto.congr' (eventually_nhdsWithin_of_forall fun d hd => by simp [P, hd])
      ((this g g.2).mono hD).tendsto
  refine le_of_tendsto (key r hr) ?_
  filter_upwards [eventually_all.2 fun j => (key _ (hρ j)).eventually_lt_const (hQ j)] with d hd
  exact hδ _ fun j => by simpa only [UnitarySimilitudeShimura.IdempotentLifting₂.eval_bind, ev_eq] using hd j
theorem Rel.loc {H : Set G} {J : Type} [Fintype J] {ρ : J → Rep N (Ol l)} {r : Rep N (Ol l)} {c : ℝ}
    (h : Rel H ρ r c) : Rel H (fun j : {j // ∀ g ∈ H, (red (ρ j) g).val.trace = (red r g).val.trace} => ρ j) r c := by
  obtain ⟨ε, e0, h⟩ := h
  have : ∀ j, ∃ u : MvPolynomial H (Ol l), ‖ev H r u‖ = 1 ∧
      ((¬ ∀ g ∈ H, (red (ρ j) g).val.trace = (red r g).val.trace) → ev H (ρ j) u = 0) := fun j => by
    by_cases a : ∀ g ∈ H, (red (ρ j) g).val.trace = (red r g).val.trace
    · exact ⟨1, by simp, fun b => (b a).elim⟩
    · push Not at a
      obtain ⟨g, hg, a⟩ := a
      refine ⟨X ⟨g, hg⟩ - C (ρ j g).val.trace, le_antisymm (ev_le _ _ _) (not_lt.1 fun b => a ?_), fun _ => by
        rw [map_sub, ev_X, ev_C, sub_self]⟩
      rw [ev_eq, ← res_iff, map_sub, eval_X, eval_C, map_sub, res_tr, res_tr, sub_eq_zero] at b
      exact b.symm
  choose u u1 u2 using this
  refine ⟨ε, e0, fun Q hQ => ?_⟩
  have := h ((∏ j, u j) * Q) fun j => by
    by_cases a : ∀ g ∈ H, (red (ρ j) g).val.trace = (red r g).val.trace
    · rw [map_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ev_le _ _ _)).trans_lt (hQ ⟨j, a⟩)
    · rwa [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ j) (u2 j a), zero_mul, norm_zero]
  simpa [u1] using this
theorem over_of {E : Cf l} (fd : FiniteDimensional ℚ_[l] E) {H : Subgroup G} {r : Rep N (Ol l)} (h : IsRep H r)
    (e : ∀ g ∈ H, ∀ i j, (gen r g).val i j ∈ E) : Over E H (red r) := by
  obtain ⟨σE, p, a, c⟩ := alg.lift_self fd h e
  exact IsLift.over (R := alg.self E fd) (lift_of ⟨h, fun _ _ => rfl⟩ p a c)
def S (H : Set G) {Pt : Type} (ρ : Pt → Rep N (Ol l)) : Subring (Pt → Ql l) :=
  (RingHom.pi fun p => ev H (ρ p)).range
theorem S_const (H : Set G) {Pt : Type} (ρ : Pt → Rep N (Ol l)) (c : Ol l) : (fun _ => (c : Ql l)) ∈ S H ρ :=
  ⟨C c, funext fun _ => ev_C _ _ _⟩
theorem adj_S (H : Set G) {Pt : Type} (ρ : Pt → Rep N (Ol l)) {E : Cf l} {s : Set (Pt → Ql l)}
    (hs : s ⊆ S H ρ) {b} (hb : b ∈ Algebra.adjoin (OE E) s) : b ∈ S H ρ := by
  induction hb using Algebra.adjoin_induction with
  | mem x h => exact hs h
  | algebraMap o => exact S_const H ρ ⟨o, o.2.2⟩
  | add x y _ _ a b => exact add_mem a b
  | mul x y _ _ a b => exact mul_mem a b
theorem core {k : Fld} {Pt : Type} [Finite Pt] (ρ : Pt → Rep N (Ol l)) (p₀ : Pt) (hN : 0 < N)
    (hρ : ∀ p, IsRep (Gal k) (ρ p)) (hI : Irr (Gal k) (red (ρ p₀)))
    (ht : ∀ p, ∀ g ∈ Gal k, (red (ρ p) g).val.trace = (red (ρ p₀) g).val.trace) :
    ∃ Y : Pt → GL (Fin N) (Ol l), Y p₀ = 1 ∧ ∀ g ∈ Gal k, (∀ p, red (cj (Y p) (ρ p)) g = red (ρ p₀) g) ∧
      ∀ a b, (fun p => (gen (cj (Y p) (ρ p)) g).val a b) ∈ S (Gal k) ρ := by
  choose E' fd' hE' using fun p => AutomorphicRepresentationsGL.LB.def_fld (ρ := gen (ρ p))
    ⟨fun a ha b hb => by simp only [gen, (hρ p).1 a ha b hb, map_mul], (hρ p).2⟩
  let E : Cf l := ⨆ p, E' p
  have fd : FiniteDimensional ℚ_[l] E := IntermediateField.finiteDimensional_iSup_of_finite
  have hE : ∀ p, ∀ g ∈ Gal k, ∀ a b, (gen (ρ p) g).val a b ∈ E := fun p g hg a b =>
    le_iSup E' p (hE' p g hg a b)
  let T : G → Pt → Ql l := fun g p => ((ρ p g).val.trace : Ol l)
  let o : ∀ p, ∀ g ∈ Gal k, OE E := fun p g hg => ⟨T g p, by
    simp only [T, ← gen_tr]; exact sum_mem fun i _ => hE p g hg i i, Subtype.prop _⟩
  let B := Algebra.adjoin (OE E) (T '' Gal k)
  let φ := (Algebra.ofId (OE E) (Ql l)).compLeft Pt
  have le : B ≤ φ.range := Algebra.adjoin_le (by rintro _ ⟨g, hg, rfl⟩; exact ⟨fun p => o p g hg, rfl⟩)
  have := noethO fd
  have : Module.Finite (OE E) φ.range := .of_surjective φ.rangeRestrict.toLinearMap φ.rangeRestrict_surjective
  have : Module.Finite (OE E) B :=
    .of_injective (Subalgebra.inclusion le).toLinearMap (Subalgebra.inclusion_injective le)
  have : Nonempty Pt := ⟨p₀⟩
  obtain ⟨C, j, jinj, hj, hle, hm⟩ := exists_completeNoetherianLocal_subring fd B fun b hb => res_mem (by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨o p₀ g hg, fun p => res_eq' ((res_tr _ _).trans ((ht p g hg).trans (res_tr _ _).symm))⟩) hb
  let i : Pt → (C.R →+* Ol l) := coord j hle
  have hT : ∀ g, ∃ x, g ∈ Gal k → j x = T g := fun g => by
    by_cases hg : g ∈ Gal k
    · obtain ⟨x, hx⟩ : T g ∈ j.range := hj ▸ Algebra.subset_adjoin ⟨g, hg, rfl⟩
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => (hg h).elim⟩
  choose t ht' using hT
  have htr : ∀ p, ∀ g ∈ Gal k, i p (t g) = (ρ p g).val.trace := fun p g hg =>
    Subtype.ext (congrFun (ht' g hg) p)
  obtain ⟨R, hR⟩ := desc C i (coord_local j hle hm) (fun x hx => jinj (by
    rw [map_zero]
    exact funext fun p => congrArg Subtype.val (hx p))) hN (over_of fd (hρ p₀) (hE p₀)) hI ρ (fun p => (hρ p).1) t htr
    fun g hg => by rw [← coord_res j hle hm p₀, ← res_tr, ← htr p₀ g hg]
  choose Z hZ using hR
  refine ⟨fun p => Z p₀ * (Z p)⁻¹, mul_inv_cancel _, fun g hg => ?_⟩
  have e : ∀ p, cj (Z p₀ * (Z p)⁻¹) (ρ p) g =
      Z p₀ * Matrix.GeneralLinearGroup.map (i p) (R ⟨g, hg⟩) * (Z p₀)⁻¹ := fun p => by
    rw [cj, hZ p ⟨g, hg⟩]; group
  refine ⟨fun p => ?_, fun a b => ?_⟩
  · rw [red, red, e, hZ p₀ ⟨g, hg⟩]
    simp only [map_mul]
    congr 2
    exact Units.ext (Matrix.ext fun a b => (coord_res j hle hm p _).trans (coord_res j hle hm p₀ _).symm)
  · have : (fun p => (gen (cj (Z p₀ * (Z p)⁻¹) (ρ p)) g).val a b) = ∑ d, (∑ c, (fun _ => ((Z p₀).val a c : Ql l)) *
        j ((R ⟨g, hg⟩).val c d)) * fun _ => ((Z p₀)⁻¹.val d b : Ql l) := by
      funext p
      rw [gen, e]
      change (((_ * _ * _ : Matrix _ _ (Ol l)) a b : Ol l) : Ql l) = _
      simp only [Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply]
      push_cast
      rfl
    rw [this]
    refine sum_mem fun d _ => mul_mem (sum_mem fun c _ => mul_mem (S_const _ _ _)
      (adj_S (E := E) (s := T '' Gal k) _ _ ?_ ?_)) (S_const _ _ _)
    · rintro _ ⟨g, hg, rfl⟩
      exact ⟨X ⟨g, hg⟩, funext fun _ => ev_X _ _ _⟩
    · change _ ∈ B
      rw [← hj]; exact ⟨_, rfl⟩
theorem small {E : Cf l} (fd : FiniteDimensional ℚ_[l] E) {R : CompleteNoetherianLocalAlgebra E} (x : R.R →ₐ[OE E] Ql l) {ε : ℝ} (e0 : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y ∈ maximalIdeal R.R ^ n, ‖x y‖ < ε := by
  obtain ⟨-, ⟨c, c1, hc⟩, -⟩ := alg.ptInt l E R x fd
  have c0 : 0 ≤ c := by simpa using hc 1 0 (zero_mem _)
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one c0 c1).eventually_lt_const e0] with n hn y hy
  exact (hc n y hy).trans_lt hn
theorem box_iso {b : ℕ} {k : Fld} {P : Ideal Zb} (t : At l k P) {σ σ' : Rep N (Ol l)} (r : IsRep (loc k P) σ)
    (r' : IsRep (loc k P) σ') (e : Iso (loc k P) σ σ') (h : TameTaylorWilesSystems.Box N b k P σ) : TameTaylorWilesSystems.Box N b k P σ' :=
  have a := PadicHodge.laws'.res N l k k P σ σ' t t le_rfl r r' e.gen
  ⟨a.1 h.1, h.2.imp fun M m => ⟨a.2 M m.1, m.2⟩⟩
end PolynomialEvaluation
open PolynomialEvaluation in
theorem crLim' (hB : PerfectRingCohomology.T.BoxCrystallineQuotientExists) : CrystallineLimit := by
  intro l _ N b k _ P r hP hl hr hI h
  have t : At l k P := ⟨inferInstance, hP, hl⟩
  rcases N.eq_zero_or_pos with rfl | hN
  · obtain ⟨J, _, ρ, D, -, -, h1, h2⟩ := h 1
    by_contra c
    have := UnitarySimilitudeShimura.IdempotentLifting₂.norm_le_of_dvd (h2 1 fun j => (c (Subsingleton.elim (ρ j) r ▸ (h1 j).2)).elim)
    simp only [map_one, OneMemClass.coe_one, norm_one, pow_one] at this
    exact this.not_gt UnitarySimilitudeShimura.IdempotentLifting₂.l_lt
  have gl := goodLoc l k P Fact.out t.1 hP
  have lo : loc k P ≤ Gal k := inf_le_right
  have rl : r ∈ Lifts (loc k P) (red r) := ⟨hr.mono lo, fun _ _ => rfl⟩
  obtain ⟨E₁, f₁, -, o⟩ := alg.over_lift gl rl
  obtain ⟨E₂, f₂, lg⟩ := largeEx l k P t.1
  have fd := fd_sup' f₁ f₂
  obtain ⟨R, u, U⟩ := univ_exists l N _ k P _ fd t.1 hP (o.mono le_sup_left)
  obtain ⟨I, hq, -⟩ := hB N l k P _ _ R u b ⟨t, fd, lg.mono le_sup_right, U⟩
  obtain ⟨x₀, hx₀⟩ := alg.pt_ex fd gl U rl
  refine (hq.pts x₀ r hx₀).1 fun y hy => ?_
  suffices a : ∀ m : ℕ, ‖x₀ y‖ ≤ ‖(l : Ql l)‖ ^ m from norm_le_zero_iff.1
    (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) UnitarySimilitudeShimura.IdempotentLifting₂.l_lt) a)
  intro m
  obtain ⟨J, _, ρ, D, hD, hc, h1, h2⟩ := h m
  obtain ⟨ε, e0, he⟩ := (rel_of hD hc (fun j => (h1 j).1) hr h2).loc
  let J' := {j // ∀ g ∈ (Gal k : Set G), (red (ρ j) g).val.trace = (red r g).val.trace}
  let ρ' : Option J' → Rep N (Ol l) := fun p => p.elim r fun j => ρ j
  have hρ' : ∀ p, IsRep (Gal k) (ρ' p) := by rintro (_ | j); exacts [hr, (h1 j).1]
  obtain ⟨Y, Y1, hY⟩ := core ρ' none hN hρ' hI (by rintro (_ | j); exacts [fun _ _ => rfl, j.2])
  have rp : ∀ p, IsRep (loc k P) (cj (Y p) (ρ' p)) := fun p => isRep_conjRep₂ ((hρ' p).mono lo) _
  choose x hx using fun p => alg.pt_ex fd gl U ⟨rp p, fun g hg => (hY g (lo hg)).1 p⟩
  obtain rfl : x₀ = x none := alg.pt_uniq fd gl.1 U hx₀ (hx none) fun g _ => by simp [cj, Y1, ρ']
  obtain ⟨n, hn⟩ := (eventually_all.2 fun p => small fd (x p) (lt_min e0 (UnitarySimilitudeShimura.IdempotentLifting₂.l_pos (l := l) m))).exists
  obtain ⟨a, ha, hya⟩ := (alg.extendedUniversalProperty₂ l N _ _ _ R u fd gl.1 U).1 y n
  have : (AlgHom.pi x) a ∈ S (Gal k) ρ' := adj_S _ _ (s := AlgHom.pi x '' {e : R.R | ∃ g ∈ loc k P, ∃ i j, e = (u g).val i j}) (by
      rintro _ ⟨_, ⟨g, hg, i, j, rfl⟩, rfl⟩
      show _ ∈ S _ _
      convert (hY g (lo hg)).2 i j using 2
      exact congrArg (fun M => M.val i j) (hx _ g hg))
    (by rw [Algebra.adjoin_image]; exact ⟨a, ha, rfl⟩)
  obtain ⟨Q, hQ⟩ := this
  have hQ' : ∀ p, ev (Gal k) (ρ' p) Q = x p a := congrFun hQ
  have := he Q fun j => by
    have z : x (some j) y = 0 := (hq.pts _ _ (hx (some j))).2
      (box_iso t ((h1 j).1.mono lo) (rp (some j)) ⟨Y (some j), fun _ _ => rfl⟩ (h1 j).2) hy
    have := (hn (some j) _ hya).trans_le (min_le_left _ _)
    rwa [map_sub, z, zero_sub, norm_neg, ← hQ'] at this
  rw [← sub_add_cancel y a, map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((hn none _ hya).trans_le (min_le_right _ _)).le (hQ' none ▸ this))
end HilbertGaloisRepresentation.A
end
end
section
open scoped Classical Matrix
open Matrix
noncomputable section
namespace HilbertGaloisRepresentation.A.UnitaryGroupElements
section sl
variable {k : Type} [Field k] {A : Type} [CommGroup A] (f : GL (Fin 2) k →* A)
def mkG (a b c e : k) (h : a * e - b * c ≠ 0) : GL (Fin 2) k :=
  GeneralLinearGroup.mkOfDetNeZero !![a, b; c, e] (by simpa [Matrix.det_fin_two_of] using h)
theorem val_mkG_eq_matrix (a b c e : k) (h) : (mkG a b c e h).val = !![a, b; c, e] := rfl
theorem one_ne (x : k) (hx0 : x ≠ 0) : x * 1 - 0 * 0 ≠ 0 := by simpa using hx0
theorem one_ne' (x : k) (hx0 : x ≠ 0) : 1 * x - 0 * 0 ≠ 0 := by simpa using hx0
theorem u_ne (b : k) : (1 : k) * 1 - b * 0 ≠ 0 := by simp
theorem l_ne (c : k) : (1 : k) * 1 - 0 * c ≠ 0 := by simp
theorem eq_one_of {a b c : A} (h : a * b * c = c * b) : a = 1 := by
  rw [mul_assoc, mul_comm c b] at h; exact mul_eq_right.1 h
theorem f_u {x : k} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (b : k) : f (mkG 1 b 0 1 (u_ne b)) = 1 := by
  have hx : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  refine eq_one_of (b := f (mkG 1 (b / (x - 1)) 0 1 (u_ne _))) (c := f (mkG x 0 0 1 (one_ne x hx0))) ?_
  rw [← map_mul, ← map_mul, ← map_mul]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [val_mkG_eq_matrix, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
theorem f_l {x : k} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (c : k) : f (mkG 1 0 c 1 (l_ne c)) = 1 := by
  have hx : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  refine eq_one_of (b := f (mkG 1 0 (c / (x - 1)) 1 (l_ne _))) (c := f (mkG 1 0 0 x (one_ne' x hx0))) ?_
  rw [← map_mul, ← map_mul, ← map_mul]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [val_mkG_eq_matrix, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
theorem f_d {a : k} (ha : a ≠ 0) : f (mkG a 0 0 a⁻¹ (by simp [ha])) = 1 := by
  refine eq_one_of (b := f (mkG 0 1 1 0 (by simp))) (c := f (mkG a 0 0 1 (one_ne a ha))) ?_
  rw [← map_mul, ← map_mul, ← map_mul]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [val_mkG_eq_matrix, Matrix.mul_apply, Fin.sum_univ_two, ha]
theorem kill {x : k} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (M : GL (Fin 2) k) (hM : M.val.det = 1) : f M = 1 := by
  rw [Matrix.det_fin_two] at hM
  by_cases hc : M.val 1 0 = 0
  · have ha : M.val 0 0 ≠ 0 := fun h => by simp [h, hc] at hM
    have e : M = mkG (M.val 0 0) 0 0 (M.val 0 0)⁻¹ (by simp [ha]) * mkG 1 (M.val 0 1 / M.val 0 0) 0 1 (u_ne _) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [val_mkG_eq_matrix, Matrix.mul_apply, Fin.sum_univ_two, hc]
      · field_simp
      · rw [hc, mul_zero, sub_zero] at hM; exact (inv_eq_of_mul_eq_one_right hM).symm
    rw [e, map_mul, f_d f ha, f_u f hx0 hx1, mul_one]
  · have e : M = mkG 1 ((M.val 0 0 - 1) / M.val 1 0) 0 1 (u_ne _) * mkG 1 0 (M.val 1 0) 1 (l_ne _) *
        mkG 1 ((M.val 1 1 - 1) / M.val 1 0) 0 1 (u_ne _) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [val_mkG_eq_matrix, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
        first | ring1 | linear_combination hM | linear_combination (-1 : k) * hM
    rw [e, map_mul, map_mul, f_u f hx0 hx1, f_l f hx0 hx1, f_u f hx0 hx1, mul_one, mul_one]
end sl
end HilbertGaloisRepresentation.A.UnitaryGroupElements
end
open scoped NumberField Classical Matrix Topology
open NumberField Filter CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicComparison (Rp GLv)
open QuaternionJacquetLanglands (U2 FormsOfLevel₃ FormsOfOpenLevel Const Has IsIsotypic₂ IsSplitPlaceEmbedding pw IntegralUnitaryLevel LocalUnitarySubgroup)
open UnitarySimilitudeShimura (GLw KOs EigV hk subgroupFixedVectors HeckeIndicator₂ SplitE)
noncomputable section
namespace HilbertGaloisRepresentation.A.UnitaryGroupElements
variable (d : CMQuaternionData)
theorem coe (a : d.F) : ((algebraMap d.F d.K a : d.K) : Qb) = (a : Qb) := rfl
theorem sk_mono {U V : Subgroup d.Γ} (h : U ≤ V) {f : d.Γ → ℂ} (hf : f ∈ FormsOfLevel₃ d.Δ ℂ V) : f ∈ FormsOfLevel₃ d.Δ ℂ U :=
  ⟨hf.1, fun k hk => hf.2 k (h hk)⟩
theorem two_ne (w : Pl d.K) : (2 : AdelicSymplecticBasics.Fv d.K w) ≠ 0 ∧ (2 : AdelicSymplecticBasics.Fv d.K w) ≠ 1 := by
  have h := (algebraMap d.K (AdelicSymplecticBasics.Fv d.K w)).injective
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have : algebraMap d.K (AdelicSymplecticBasics.Fv d.K w) 2 = algebraMap d.K _ 0 := by rw [map_ofNat, map_zero, e]
    exact two_ne_zero (h this)
  · have : algebraMap d.K (AdelicSymplecticBasics.Fv d.K w) 2 = algebraMap d.K _ 1 := by rw [map_ofNat, map_one, e]
    exact OfNat.ofNat_ne_one 2 (h this)
theorem det_i {w : Pl d.K} (i : GLw w 2 →* d.Γ) (h : GLw w 2) (hh : h.val.det = 1) : (i h).1.val.det = 1 := by
  have e := kill (Matrix.GeneralLinearGroup.det.comp ((U2 d.C).subtype.comp i)) (two_ne d w).1 (two_ne d w).2 h hh
  have := congrArg Units.val e
  simpa using this
theorem map_mem_Uv_of_isI {w : Pl d.K} {i : GLw w 2 →* d.Γ} (hi : IsSplitPlaceEmbedding d.C w i) (h : GLw w 2) : i h ∈ LocalUnitarySubgroup d.C w :=
  Subgroup.mem_iInf.2 fun u => Subgroup.mem_iInf.2 fun hu => MonoidHom.mem_ker.2 ((hi h).2 u hu.1 hu.2)
variable {d}
theorem inc (hS : QuaternionJacquetLanglands.UnitaryGroupLatticeProperties) : ∀ w, conjPlace d.K w ≠ w → ∃ i : GLw w 2 →* d.Γ, IsSplitPlaceEmbedding d.C w i ∧ Continuous i ∧
    Continuous (pw d.C w) ∧ (∀ h g, pw d.C w g = 1 → Commute (i h) g) ∧ (∀ i', IsSplitPlaceEmbedding d.C w i' → i' = i) ∧
    (∀ h, h.val.det = 1 → (i h).1.val.det = 1) ∧ ∀ δ ∈ d.Δ, pw d.C w δ = 1 → δ = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, hδ, -, hsp⟩ := hS d.F d.K d.C d.Q (coe d) d.two
  intro w hw
  obtain ⟨⟨i, hi⟩, H⟩ := hsp w hw
  obtain ⟨hc, hU, hcomm, -⟩ := H i hi
  refine ⟨i, hi, hc, (AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ w).comp continuous_subtype_val, fun h g hg => (hcomm g h hg).symm,
    fun i' hi' => MonoidHom.ext fun h => ?_, fun h hh => det_i d i h hh, fun δ hδ' hp => (hδ δ hδ').1 w hp⟩
  rw [hU _ (map_mem_Uv_of_isI d hi' h), (hi' h).1]
theorem cls (hS : QuaternionJacquetLanglands.UnitaryGroupLatticeProperties) : ∀ U : Subgroup d.Γ, IsOpen (U : Set d.Γ) → ∃ Y : Finset d.Γ, ∀ g, ∃ δ ∈ d.Δ,
    ∃ y ∈ Y, ∃ u ∈ U, g = δ * y * u := (hS d.F d.K d.C d.Q (coe d) d.two).2.2.2.2.2.2.1
theorem fin (hS : QuaternionJacquetLanglands.UnitaryGroupLatticeProperties) : ∀ U : Subgroup d.Γ, IsCompact (U : Set d.Γ) → ∀ g,
    {u | u ∈ U ∧ g * u * g⁻¹ ∈ d.Δ}.Finite := by
  obtain ⟨-, -, -, -, -, -, -, hfin, -⟩ := hS d.F d.K d.C d.Q (coe d) d.two
  intro U hU g
  have hA := hfin _ (hU.image (f := fun u => g * u * g⁻¹) (by fun_prop))
  refine (hA.preimage (f := fun u => g * u * g⁻¹) (fun a _ b _ e => by simpa using e)).subset ?_
  rintro u ⟨hu, hd⟩
  exact ⟨⟨u, hu, rfl⟩, hd⟩
theorem lev (hS : QuaternionJacquetLanglands.UnitaryGroupLatticeProperties) : ∀ f ∈ FormsOfOpenLevel d.Δ ℂ, ∃ U, d.IsOpenCompactLevel U ∧ f ∈ FormsOfLevel₃ d.Δ ℂ U := by
  obtain ⟨hKo, hKc, -⟩ := hS d.F d.K d.C d.Q (coe d) d.two
  let T : Submodule ℂ (d.Γ → ℂ) :=
    { carrier := {f | ∃ U, d.IsOpenCompactLevel U ∧ f ∈ FormsOfLevel₃ d.Δ ℂ U}
      add_mem' := by
        rintro f g ⟨U, hU, hf⟩ ⟨V, hV, hg⟩
        refine ⟨U ⊓ V, ⟨?_, ?_⟩, add_mem (sk_mono d inf_le_left hf) (sk_mono d inf_le_right hg)⟩
        · rw [Subgroup.coe_inf]; exact hU.1.inter hV.1
        · rw [Subgroup.coe_inf]; exact hU.2.inter_right (Subgroup.isClosed_of_isOpen _ hV.1)
      zero_mem' := ⟨IntegralUnitaryLevel d.C, ⟨hKo, hKc⟩, zero_mem _⟩
      smul_mem' := fun c f ⟨U, hU, hf⟩ => ⟨U, hU, Submodule.smul_mem _ c hf⟩ }
  have hT : FormsOfOpenLevel d.Δ ℂ ≤ T := iSup₂_le fun K hK f hf => by
    refine ⟨K ⊓ IntegralUnitaryLevel d.C, ⟨?_, ?_⟩, sk_mono d inf_le_left hf⟩
    · rw [Subgroup.coe_inf]; exact IsOpen.inter hK hKo
    · rw [Subgroup.coe_inf]; exact hKc.inter_left (Subgroup.isClosed_of_isOpen K hK)
  exact fun f hf => hT hf
end HilbertGaloisRepresentation.A.UnitaryGroupElements
end
open scoped NumberField Classical Matrix Topology
open NumberField Filter CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicComparison (Rp GLv)
open QuaternionJacquetLanglands (U2 FormsOfLevel₃ FormsOfOpenLevel Const Has IsIsotypic₂ IsSplitPlaceEmbedding pw IntegralUnitaryLevel LocalUnitarySubgroup)
open UnitarySimilitudeShimura (GLw KOs EigV hk subgroupFixedVectors HeckeIndicator₂ SplitE)
noncomputable section
namespace HilbertGaloisRepresentation.A.UnitaryGroupElements
variable {d : CMQuaternionData}
theorem good_out (hS : QuaternionJacquetLanglands.UnitaryGroupLatticeProperties) {U : Subgroup d.Γ} (hU : IsCompact (U : Set d.Γ)) :
    ∀ᶠ w in cofinite, ∀ u ∈ U, pw d.C w u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := by
  obtain ⟨hKo, -, hKm, -⟩ := hS d.F d.K d.C d.Q (coe d) d.two
  obtain ⟨t, -, ht⟩ := hU.elim_nhds_subcover (fun y => (fun g => y⁻¹ * g) ⁻¹' (IntegralUnitaryLevel d.C : Set d.Γ))
    fun y _ => (hKo.preimage (by fun_prop)).mem_nhds (by simp)
  refine ((Filter.eventually_all_finset t).2 fun y _ => AutomorphicRepresentationsGL.Loc.eventually_localComponent_mem_integral₂ y.1).mono fun w hw u hu => ?_
  obtain ⟨y, hy, hu'⟩ := Set.mem_iUnion₂.1 (ht hu)
  have e : u = y * (y⁻¹ * u) := by group
  rw [e, map_mul]
  exact mul_mem (hw y hy) ((hKm _).1 hu' w)
theorem good_in (hS : QuaternionJacquetLanglands.UnitaryGroupLatticeProperties) {U : Subgroup d.Γ} (hU : IsOpen (U : Set d.Γ)) :
    ∀ᶠ w in cofinite, ∀ i, IsSplitPlaceEmbedding d.C w i → ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2), i k ∈ U := by
  obtain ⟨-, -, -, -, -, hK2, -⟩ := hS d.F d.K d.C d.Q (coe d) d.two
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 hU
  have h1 : (1 : QuaternionJacquetLanglands.FiniteAdelicGL2 d.K) ∈ O := by
    have : (1 : d.Γ) ∈ ((↑) : d.Γ → QuaternionJacquetLanglands.FiniteAdelicGL2 d.K) ⁻¹' O := hOU ▸ U.one_mem
    simpa using this
  obtain ⟨S, V, hV, hSV⟩ := SimpleTraceFormula.Soft.exists_product_nhds_one_subset O (hO.mem_nhds h1)
  have E : ∀ᶠ w in cofinite, w ∉ S ∧ conjPlace d.K w ∉ S :=
    Filter.eventually_cofinite.2 ((S.finite_toSet.union (S.finite_toSet.image (conjPlace d.K))).subset fun w hw => by
      by_cases h : w ∈ S
      · exact Or.inl h
      · refine Or.inr ⟨conjPlace d.K w, ?_, cPl_cPl w⟩
        by_contra h'; exact hw ⟨h, h'⟩)
  refine E.mono fun w hw i hi k hk => ?_
  have hc := hw.2
  have : ((i k : d.Γ) : QuaternionJacquetLanglands.FiniteAdelicGL2 d.K) ∈ O := by
    refine hSV _ (fun v hv => ?_) fun v hv => ?_
    · have e : pw d.C v (i k) = 1 := (hi k).2 v (fun h => hw.1 (h ▸ hv)) fun h => hc (h ▸ hv)
      exact (show SimpleTraceFormula.cp v ((i k : d.Γ) : QuaternionJacquetLanglands.FiniteAdelicGL2 d.K) = 1 from e) ▸ mem_of_mem_nhds (hV v)
    · by_cases h₁ : v = w
      · subst h₁; show pw d.C v (i k) ∈ _; rw [(hi k).1]; exact hk
      by_cases h₂ : v = conjPlace d.K w
      · subst h₂; exact hK2 w (i k) (by rw [(hi k).1]; exact hk)
      exact (show pw d.C v (i k) ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2) from ((hi k).2 v h₁ h₂).symm ▸ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)).one_mem)
  have h' : i k ∈ ((↑) : d.Γ → QuaternionJacquetLanglands.FiniteAdelicGL2 d.K) ⁻¹' O := this
  rw [hOU] at h'; exact h'
theorem good (hS : QuaternionJacquetLanglands.UnitaryGroupLatticeProperties) : ∀ U, d.IsOpenCompactLevel U → ∀ᶠ w in cofinite, ∀ i, conjPlace d.K w ≠ w → IsSplitPlaceEmbedding d.C w i →
    d.At U i (KOs w 2) := fun _ hU => ((good_out hS hU.2).and (good_in hS hU.1)).mono fun w hw i _ hi =>
  ⟨hi, fun u hu => UnitarySimilitudeShimura.LocalHeckeLift.kos_eq (w := w) (N := 2) ▸ hw.1 u hu, fun k hk =>
    hw.2 i hi k (UnitarySimilitudeShimura.LocalHeckeLift.kos_eq (w := w) (N := 2) ▸ hk)⟩
end HilbertGaloisRepresentation.A.UnitaryGroupElements
end
end
section
open scoped NumberField Classical Matrix Topology
open NumberField Filter CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicComparison (Rp GLv)
open UnitarySimilitudeShimura (GLw KOs EigV hk subgroupFixedVectors HeckeIndicator₂ SplitE)
noncomputable section
namespace HilbertGaloisRepresentation.A.UnitaryGroupElements
variable {E : Type} [Field E] [NumberField E] {w : Pl E}
theorem kos_open' : IsOpen (KOs w 2 : Set (GLw w 2)) := by rw [UnitarySimilitudeShimura.LocalHeckeLift.kos_eq]; exact SymplecticTransfer.integralGLSubgroup_open
theorem kos_cpt' : IsCompact (KOs w 2 : Set (GLw w 2)) := by rw [UnitarySimilitudeShimura.LocalHeckeLift.kos_eq]; exact SymplecticTransfer.integralGLSubgroup_compact
theorem irr_top (σ : Rp (GLv (Fin 2) w)) (hσ : σ.Good) : UnitarySimilitudeShimura.HS.Irr σ.π ⊤ := by
  obtain ⟨-, hnt, hirr⟩ := hσ
  exact ⟨fun h => by
    obtain ⟨a, b, hab⟩ := hnt
    exact hab ((Submodule.eq_bot_iff _).1 h a trivial ▸ ((Submodule.eq_bot_iff _).1 h b trivial).symm),
    fun _ _ _ => trivial, fun P _ hP => hirr P hP⟩
theorem loc_scal (σ : Rp (GLv (Fin 2) w)) (hσ : σ.Good) (j : ℕ) :
    ∃ s : ℂ, ∀ y ∈ subgroupFixedVectors (KOs w 2) σ.π, hk (KOs w 2) σ.π (HeckeIndicator₂ w 2 j) y = s • y := by
  set M := subgroupFixedVectors (KOs w 2) σ.π
  obtain ⟨W₀, hW₀, hM₀⟩ := (SimpleTraceFormula.adm_gl hσ).2 _ kos_open'
  have : FiniteDimensional ℂ M := Submodule.finiteDimensional_of_le (S₂ := W₀)
    fun y hy => hM₀ y fun k hk => UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.1 hy k hk
  by_cases hM : M = ⊥
  · exact ⟨0, fun x hx => by rw [hM, Submodule.mem_bot] at hx; rw [hx, map_zero, smul_zero]⟩
  have hT := UnitarySimilitudeShimura.LocalHeckeLift.heckeFunction_heckeIndicator (w := w) (N := 2) j
  set f := hk (KOs w 2) σ.π (HeckeIndicator₂ w 2 j)
  have sM : ∀ x ∈ M, f x ∈ M := fun x hx => UnitarySimilitudeShimura.Hk.heckeOperator_mem_fixedVectors₃ hT hx
  have : Nontrivial M := Submodule.nontrivial_iff_ne_bot.2 hM
  obtain ⟨s, hs⟩ := Module.End.exists_eigenvalue (f.restrict sM)
  obtain ⟨v, hv⟩ := hs.exists_hasEigenvector
  set W : Submodule ℂ σ.Y := M ⊓ LinearMap.ker (f - s • 1)
  have hW : ∀ x, x ∈ W ↔ x ∈ M ∧ f x = s • x := fun x => by
    simp only [W, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, sub_eq_zero]
  have hst : ∀ φ, UnitarySimilitudeShimura.HFn (KOs w 2) φ → ∀ x ∈ W, hk (KOs w 2) σ.π φ x ∈ W := by
    intro φ hφ x hx
    obtain ⟨hxM, hfx⟩ := (hW x).1 hx
    refine (hW _).2 ⟨UnitarySimilitudeShimura.Hk.heckeOperator_mem_fixedVectors₃ hφ hxM, ?_⟩
    show hk _ _ _ (hk _ _ φ x) = _
    rw [← UnitarySimilitudeShimura.Hk.heckeOperator_conv hT hφ hxM, UnitarySimilitudeShimura.LocalHeckeLift.conv_comm hT hφ, UnitarySimilitudeShimura.Hk.heckeOperator_conv hφ hT hxM]
    show hk _ _ φ (f x) = _
    rw [hfx, map_smul]
  have hne : W ≠ ⊥ := by
    intro h
    have hv1 : (v : σ.Y) ∈ W := (hW _).2 ⟨v.2, by
      have := Module.End.mem_eigenspace_iff.1 hv.1
      exact congrArg Subtype.val this⟩
    rw [h, Submodule.mem_bot] at hv1
    exact hv.2 (Subtype.ext hv1)
  have hWM := (UnitarySimilitudeShimura.HS.simple kos_open' kos_cpt' (irr_top σ hσ) (W := W) (by
    rw [top_inf_eq]; exact inf_le_left) hst).resolve_left hne
  refine ⟨s, fun x hx => ?_⟩
  rw [top_inf_eq] at hWM
  exact ((hW x).1 (hWM ▸ hx)).2
theorem loc_eig (σ : Rp (GLv (Fin 2) w)) (hσ : σ.Good) : ∃ α : Fin 2 → ℂ, ∃ t : ℕ → ℂ,
    (∀ j ≤ 2, ∀ y ∈ subgroupFixedVectors (KOs w 2) σ.π, hk (KOs w 2) σ.π (HeckeIndicator₂ w 2 j) y = t j • y) ∧
    UnitarySimilitudeShimura.hpoly 2 (UnitarySimilitudeShimura.qw w) t = ∏ i, (X - C (α i)) := by
  obtain ⟨s₁, h₁⟩ := loc_scal σ hσ 1
  obtain ⟨s₂, h₂⟩ := loc_scal σ hσ 2
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (s₁ ^ 2 - 4 * ((UnitarySimilitudeShimura.qw w : ℂ) * s₂))
  let t : ℕ → ℂ := fun j => if j = 0 then 1 else if j = 1 then s₁ else s₂
  refine ⟨![(s₁ + z) / 2, (s₁ - z) / 2], t, fun j hj y hy => ?_, ?_⟩
  · interval_cases j
    · simp [t, UnitarySimilitudeShimura.D.hk_Tj_zero_apply_of_fixed hy]
    · simpa [t] using h₁ y hy
    · simpa [t] using h₂ y hy
  · have e : UnitarySimilitudeShimura.hpoly 2 (UnitarySimilitudeShimura.qw w) t = X ^ 2 - C s₁ * X + C ((UnitarySimilitudeShimura.qw w : ℂ) * s₂) := by
      simp [UnitarySimilitudeShimura.hpoly, Finset.sum_range_succ, t, ← C_mul_X_pow_eq_monomial]; ring_nf
    rw [e, Fin.prod_univ_two]
    have e2 : (UnitarySimilitudeShimura.qw w : ℂ) * s₂ = (s₁ + z) / 2 * ((s₁ - z) / 2) := by linear_combination (-1 / 4 : ℂ) * hz
    have e1 : s₁ = (s₁ + z) / 2 + (s₁ - z) / 2 := by ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [e2]; conv_lhs => rw [e1]
    simp only [map_add, map_mul]; ring_nf
end HilbertGaloisRepresentation.A.UnitaryGroupElements
end
open scoped NumberField Classical Matrix Topology
open NumberField Filter CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicComparison (Rp GLv)
open QuaternionJacquetLanglands (U2 FormsOfLevel₃ FormsOfOpenLevel Const Has IsIsotypic₂ IsSplitPlaceEmbedding pw IntegralUnitaryLevel LocalUnitarySubgroup)
open UnitarySimilitudeShimura (GLw KOs EigV hk subgroupFixedVectors HeckeIndicator₂ SplitE)
noncomputable section
namespace HilbertGaloisRepresentation.A.UnitaryGroupElements
section gen
variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
theorem sum_cosets_mem_fixedVectors {L M : Subgroup G} [Fintype (L ⧸ M.subgroupOf L)] (ρ : G →* Module.End ℂ V) {z : V}
    (hz : z ∈ subgroupFixedVectors M ρ) : ∑ κ : L ⧸ M.subgroupOf L, ρ (κ.out : L) z ∈ subgroupFixedVectors L ρ := by
  refine UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.2 fun a ha => ?_
  rw [map_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (MulAction.toPerm (⟨a, ha⟩ : L)) fun κ : L ⧸ M.subgroupOf L => ρ (κ.out : L) z)
  refine Finset.sum_congr rfl fun κ _ => ?_
  show ρ a (ρ (κ.out : L) z) = ρ (((⟨a, ha⟩ : L) • κ).out : L) z
  have e : (⟨a, ha⟩ : L) • κ = (((⟨a, ha⟩ : L) * κ.out : L) : L ⧸ M.subgroupOf L) := by
    conv_lhs => rw [← QuotientGroup.out_eq' κ]
    rfl
  obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul (M.subgroupOf L) ((⟨a, ha⟩ : L) * κ.out)
  rw [e, hm]
  have hm' : ((m : L) : G) ∈ M := m.2
  simp only [Subgroup.coe_mul, map_mul, Module.End.mul_apply]
  rw [UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.1 hz _ hm']
theorem hecke_comm_equivariant_map {K : Subgroup G} {σ : Rp G} {ρ : G →* Module.End ℂ V} (j : σ.Y →ₗ[ℂ] V)
    (hj : ∀ g y, j (σ.π g y) = ρ g (j y)) {φ : G → ℤ} (hφ : UnitarySimilitudeShimura.HFn K φ) (y : σ.Y) :
    hk K ρ φ (j y) = j (hk K σ.π φ y) := by
  have h0 : ∀ δ ∉ UnitarySimilitudeShimura.Hk.sup hφ, φ δ.out = 0 := fun δ h => by
    by_contra h'; exact h ((UnitarySimilitudeShimura.Hk.mem_sup hφ).2 h')
  rw [UnitarySimilitudeShimura.Hk.hk_apply_eq_sum_of_support_subset (ρ := ρ) φ _ h0, UnitarySimilitudeShimura.Hk.hk_apply_eq_sum_of_support_subset (ρ := σ.π) φ _ h0, map_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [map_zsmul, hj]
def stab (σ : Rp G) (y : σ.Y) : Subgroup G where
  carrier := {g | σ.π g y = y}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_mul, Module.End.mul_apply] at *; rw [hb, ha]
  one_mem' := by simp
  inv_mem' {a} ha := by
    simp only [Set.mem_setOf_eq] at *
    conv_lhs => rw [← ha]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
theorem eig_span [TopologicalSpace G] [IsTopologicalGroup G] {K : Subgroup G} (hKc : IsCompact (K : Set G))
    (ρ : G →* Module.End ℂ V) (σ : Rp G) (hsm : SymplecticTransfer.Smooth σ.π) {φ : G → ℤ} (hφ : UnitarySimilitudeShimura.HFn K φ) {s : ℂ}
    (hs : ∀ y ∈ subgroupFixedVectors K σ.π, hk K σ.π φ y = s • y) {f : V}
    (hf : f ∈ Submodule.span ℂ {f | ∃ j : σ.Y →ₗ[ℂ] V, (∀ g y, j (σ.π g y) = ρ g (j y)) ∧ ∃ y, f = j y})
    (hK : f ∈ subgroupFixedVectors K ρ) : hk K ρ φ f = s • f := by
  set W : Submodule ℂ V := subgroupFixedVectors K ρ ⊓ LinearMap.ker (hk K ρ φ - s • 1)
  have hW : ∀ x, x ∈ W ↔ x ∈ subgroupFixedVectors K ρ ∧ hk K ρ φ x = s • x := fun x => by
    simp only [W, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, sub_eq_zero]
  have hQ : f ∈ UnitarySimilitudeShimura.HS.AveragesInSubspace K ρ W := by
    refine Submodule.span_le.2 ?_ hf
    rintro _ ⟨j, hj, y, rfl⟩
    refine ⟨stab σ y, hsm y, fun L hL hle => ?_⟩
    haveI := UnitarySimilitudeShimura.HS.fin_idx hKc hL
    letI := Fintype.ofFinite (K ⧸ L.subgroupOf K)
    rw [UnitarySimilitudeShimura.HS.avg_apply]
    have e : ∑ κ : K ⧸ L.subgroupOf K, ρ (κ.out : K) (j y) =
        j (∑ κ : K ⧸ L.subgroupOf K, σ.π (κ.out : K) y) := by
      rw [map_sum]; simp only [hj]
    have hz := sum_cosets_mem_fixedVectors (L := K) (M := L) σ.π (z := y) (UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.2 fun a ha => hle ha)
    rw [e]
    refine (hW _).2 ⟨UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.2 fun a ha => by rw [← hj, UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.1 hz a ha], ?_⟩
    rw [hecke_comm_equivariant_map j hj hφ, hs _ hz, map_smul]
  obtain ⟨L₀, h₀, H⟩ := hQ
  have h := H L₀ h₀ le_rfl
  haveI := UnitarySimilitudeShimura.HS.fin_idx hKc h₀
  letI := Fintype.ofFinite (K ⧸ L₀.subgroupOf K)
  haveI : Nonempty (K ⧸ L₀.subgroupOf K) := ⟨QuotientGroup.mk 1⟩
  rw [UnitarySimilitudeShimura.HS.avg_fix hK] at h
  exact ((hW _).1 ((W.smul_mem_iff (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).1 h)).2
end gen
variable {d : CMQuaternionData}
theorem scal : ∀ x w i, d.IsIsotypicPiece x → conjPlace d.K w ≠ w → IsSplitPlaceEmbedding d.C w i → ∃ α, ∀ f ∈ x,
    f ∈ subgroupFixedVectors (KOs w 2) (d.ρ i) → EigV w 2 (d.ρ i) f α := by
  intro x w i hx hw hi
  obtain ⟨σ, hσ, -, hI⟩ := hx.2.2 w i hw hi
  obtain ⟨α, t, ht, hp⟩ := loc_eig σ hσ
  refine ⟨α, fun f hf hK => ⟨hK, t, fun j hj => ?_, hp⟩⟩
  refine eig_span kos_cpt' (d.ρ i) σ hσ.1 (UnitarySimilitudeShimura.LocalHeckeLift.heckeFunction_heckeIndicator j) (ht j hj) ?_ hK
  refine Submodule.span_mono ?_ (hI hf)
  rintro _ ⟨J, -, hJ, y, rfl⟩
  exact ⟨J, hJ, y, rfl⟩
theorem pc_res_of_const_of_pair (hR : QuaternionJacquetLanglands.RestrictionToUnitaryGroup) (σ χ) (hc : Const d.Q.Γ σ) (hp : QuaternionJacquetLanglands.Pair σ χ) : d.IsIsotypicPiece (QuaternionJacquetLanglands.Res d.C σ χ) := by
  obtain ⟨-, -, -, -, hSF, -, hst, -, hsp, -⟩ := hR d.F d.K d.C d.Q (coe d) d.two σ χ hc hp
  refine ⟨hSF, hst, fun w i hw hi => ?_⟩
  obtain ⟨⟨τ, hτ⟩, H⟩ := hsp w hw
  obtain ⟨h1, h2, h3⟩ := H τ i hτ hi
  exact ⟨τ, h1, h2, h3⟩
theorem span (hP : QuaternionJacquetLanglands.UnitaryFormsSpannedByQuaternionic) (hR : QuaternionJacquetLanglands.RestrictionToUnitaryGroup) :
    ∀ U, d.IsOpenCompactLevel U → FormsOfLevel₃ d.Δ ℂ U ≤ ⨆ x ∈ {x | d.IsIsotypicPiece x}, x ⊓ FormsOfLevel₃ d.Δ ℂ U := by
  intro U hU
  obtain ⟨-, hsp⟩ := hP d.F d.K d.C d.Q (coe d) d.two
  have hSF : FormsOfOpenLevel d.Δ ℂ ≤ FormsOfLevel₃ d.Δ ℂ ⊥ := iSup₂_le fun K _ f hf => sk_mono d bot_le hf
  have hle : FormsOfLevel₃ d.Δ ℂ U ≤ FormsOfOpenLevel d.Δ ℂ := le_iSup₂ (f := fun (K : Subgroup d.Γ)
    (_ : K ∈ {K : Subgroup d.Γ | IsOpen (K : Set d.Γ)}) => FormsOfLevel₃ d.Δ ℂ K) U hU.1
  refine (hsp U (fun _ => 1) (FormsOfLevel₃ d.Δ ℂ U) hU.2 fun Φ => ⟨fun h => ⟨hle h, fun k hk x => by
    rw [one_mul]; exact h.2 k hk x⟩, fun h => ⟨(hSF h.1).1, fun k hk x => by rw [h.2 k hk x, one_mul]⟩⟩).trans
    (iSup_le fun p => ?_)
  exact le_iSup₂_of_le (QuaternionJacquetLanglands.Res d.C p.1.1 p.1.2) (pc_res_of_const_of_pair hR _ _ p.2.1 p.2.2) le_rfl
end HilbertGaloisRepresentation.A.UnitaryGroupElements
end
end
