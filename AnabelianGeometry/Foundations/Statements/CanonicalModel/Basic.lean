import Mathlib
import AnabelianGeometry.Foundations.FuchsianUniformization.Statement
import AnabelianGeometry.Foundations.Statements.CanonicalModel.Reciprocity
noncomputable section
open Classical UpperHalfPlane NumberField IsDedekindDomain Topology
open scoped MatrixGroups
namespace PadicSections.G.ShimuraCanonicalModel
open PadicSections.Fuchs (FiniteAdelesOf₂ FiniteAdelicQuaternionAlgebra co IsIntegralQuaternion IsQuaternionUnitOneModLevel mr IsRationalImage IsTowerMeromorphicFunction MeromorphicFunctionField₂ IsCocompactFuchsian HasCentralStabilizer A3)
abbrev Qb : Type := algebraicClosure ℚ ℂ
def IsPadicPlaceOfComplex (p : ℕ) (O : ValuationSubring ℂ) : Prop := ∃ (_ : Fact p.Prime) (j : ℂ →+* ℂ_[p]), (∀ c, c ∈ O ↔ ‖j c‖ ≤ 1) ∧ ∀ z, z ∈ j.range ↔ IsAlgebraic ℚ_[p] z
def S0 : Prop := ∀ (p : ℕ) [Fact p.Prime] (u : ValuationSubring Qb), u.valuation (p : Qb) < 1 → ∃ j : Qb →+* PadicAlgCl p, (∀ c, c ∈ u ↔ ‖j c‖ ≤ 1) ∧
  ∀ (m : ℕ) (t : Fin m → ℂ) (a : Fin m → Qb), AlgebraicIndependent ℚ t → ∃ e : ℂ ≃+* PadicAlgCl p, (∀ c : Qb, e c = j c) ∧ ∀ s, ‖e (t s) - j (a s)‖ < 1
abbrev AbsoluteGaloisGroupRationals : Type := Qb ≃ₐ[ℚ] Qb
def IsFrobeniusAtValuation₂ {Ω : Type} [Field Ω] [Algebra ℚ Ω] (p : ℕ) (u : ValuationSubring Ω) (σ : Ω ≃ₐ[ℚ] Ω) : Prop := p.Prime ∧ u.valuation (p : Ω) < 1 ∧ ∀ z ∈ u, u.valuation (σ z - z ^ p) < 1
def jj (g : SL(2, ℝ)) (h : ℍ) : ℂ := ((g 1 0 : ℝ) * (h : ℂ) + (g 1 1 : ℝ)) ^ 2
def Fr (Γ : Subgroup SL(2, ℝ)) : Prop := IsCocompactFuchsian Γ ∧ -1 ∈ Γ ∧ ∀ z, HasCentralStabilizer Γ z
structure ShimuraDatum (G : Type) [Group G] where
  De : Subgroup (G × SL(2, ℝ))
  Z : Subgroup G
  V : ℕ+ → Subgroup G
  L : IntermediateField ℚ Qb
  pi : ℍ → ValuationSubring Qb → G
namespace ShimuraDatum
variable {G M : Type} [Group G] [Field M] [Algebra ℂ M] (S : ShimuraDatum G) (X : MeromorphicFunctionField₂ M)
def U (N : ℕ+) : Subgroup G := S.V N ⊔ S.Z
def ComponentFuchsianGroup (N : ℕ+) (y : G) : Subgroup SL(2, ℝ) := (S.De ⊓ ((S.U N).map (MulAut.conj y).toMonoidHom).prod ⊤).map (MonoidHom.snd _ _)
def LevelEquivalent (N : ℕ+) (z : ℍ) (y : G) (z' : ℍ) (y' : G) : Prop := ∃ d ∈ S.De, d.2 • z = z' ∧ y'⁻¹ * d.1 * y ∈ S.U N
def PointStabilizerSet (h : ℍ) : Set G := {γ | ∃ g, (γ, g) ∈ S.De ∧ g • h = h}
def StabilizerCentralizer (h : ℍ) : Subgroup G := Subgroup.centralizer (S.PointStabilizerSet h)
def IsCMPoint (h : ℍ) : Prop := ∃ d ∈ S.De, d.2 • h = h ∧ d.2 1 0 ≠ 0
def E (h : ℍ) : IntermediateField ℚ Qb := S.L ⊔ IntermediateField.adjoin ℚ {c | ∃ d ∈ S.De, d.2 • h = h ∧ (c : ℂ) = jj d.2 h}
def W (h : ℍ) : Subgroup AbsoluteGaloisGroupRationals := (S.E h).fixingSubgroup
def IsHeckeNeighbourSet (N : ℕ+) (p : ℕ) (Y H : Set G) : Prop := ∃ (la : G → Fin (p + 1)) (ac : S.U N →* Equiv.Perm (Fin (p + 1))),
  (∀ x ∈ H, x⁻¹ ∈ H ∧ (∀ k : S.U N, k * x ∈ H ∧ la (k * x) = ac k (la x)) ∧ (∀ x' ∈ H, la x = la x' ↔ x⁻¹ * x' ∈ S.U N) ∧
    ∀ m : ℕ, ∀ k ∈ S.U N, x⁻¹ * k * x ∈ S.U (3 ^ m * N) → k ∈ S.U (3 ^ m * N)) ∧
  ∀ y ∈ Y, ∀ i, ∃ d ∈ S.De, ∃ k : S.U N, y⁻¹ * d.1 * y = k ∧ ac k i ≠ i
def IsCMPointWithNeighbourElement (N : ℕ+) (p : ℕ) (u : ValuationSubring Qb) (H : Set G) (h : ℍ) (y : G) : Prop := S.IsCMPoint h ∧ S.pi h u ∈ S.StabilizerCentralizer h ∧ y⁻¹ * S.pi h u * y ∈ H ∧
  ∀ (k : ℕ), ∀ d ∈ S.De, d.2 • h = h → y⁻¹ * d.1⁻¹ * S.pi h u ^ k * y ∈ S.U N → ∃ c : Qb, (c : ℂ) = jj d.2 h ∧ u.valuation c = u.valuation (p : Qb) ^ k
structure Ok [TopologicalSpace G] : Prop where
  top : IsTopologicalGroup G ∧ T2Space G ∧ (∀ s ∈ 𝓝 (1 : G), ∃ N, (S.V N : Set G) ⊆ s) ∧ ∀ N, IsCompact (S.V N : Set G) ∧ IsOpen (S.V N : Set G) ∧
    (∀ N', N ∣ N' → S.V N' ≤ S.V N) ∧ ∀ y ∈ S.V N, y ^ 3 ∈ S.V (3 * N) ∧ ∀ x ∈ S.V 1, x * y * x⁻¹ ∈ S.V N
  cen : S.Z ≤ Subgroup.center G ∧ IsClosed (S.Z : Set G) ∧ (∀ γ ∈ S.Z, (γ, -1) ∈ S.De) ∧ ∀ d ∈ S.De, (d.1 ∈ S.Z ↔ d.2 = 1 ∨ d.2 = -1) ∧
    ∀ y N, (∀ m : ℕ, y⁻¹ * d.1 * y ∈ S.U (3 ^ m * N)) → d.1 ∈ S.Z
  fu : ∀ N y, Fr (S.ComponentFuchsianGroup N y)
  fin : ∃ R : Finset G, ∀ y, ∃ r ∈ R, ∃ d ∈ S.De, r⁻¹ * d.1 * y ∈ S.V 1
  cm : ∀ h, S.IsCMPoint h → FiniteDimensional ℚ (S.E h) ∧ (∀ s ∈ S.StabilizerCentralizer h, ∀ t ∈ S.StabilizerCentralizer h, s * t = t * s) ∧ S.PointStabilizerSet h ⊆ S.StabilizerCentralizer h ∧
    ∃ C : Set G, IsCompact C ∧ ∀ t ∈ S.StabilizerCentralizer h, ∃ s ∈ S.PointStabilizerSet h, s * t ∈ C
  inf : ∀ h : ℍ, ∃ C : Set ℍ, IsCompact C ∧ {z | z ∈ C ∧ ∃ d ∈ S.De, d.2 • h = z}.Infinite
  gen : (∃ h, S.IsCMPoint h) ∧ S.L.fixingSubgroup ≤ ⨆ (h) (_ : S.IsCMPoint h), S.W h
  sn : ∀ a : G × SL(2, ℝ), (∀ d ∈ S.De, a * d * a⁻¹ ∈ S.De) → a ∈ S.De
  pa : ∀ N (I : Finset (ℍ × G)) (Y : Finset G), ∃ n : ℕ, n ≠ 0 ∧ ∀ p u σ, IsFrobeniusAtValuation₂ p u σ → ¬ p ∣ n → σ ∈ S.L.fixingSubgroup →
    ∃ H, S.IsHeckeNeighbourSet N p Y H ∧ ∀ x ∈ I, S.IsCMPoint x.1 → σ ∈ S.W x.1 → S.IsCMPointWithNeighbourElement N p u H x.1 x.2
def IsEquivariantOfLevel (N : ℕ+) (φ : G → M) : Prop := (∀ d ∈ S.De, ∀ y, φ (d.1 * y) = X.act d.2 (φ y)) ∧ ∀ y, ∀ k ∈ S.U N, φ (y * k) = φ y
def Tr (R : Subalgebra ℂ (G → M)) : Prop := ∀ φ, φ ∈ R ↔ ∃ N, S.IsEquivariantOfLevel X N φ
def IsDoubleCosetRepresentatives (N : ℕ+) (c : G → G) : Prop := (Set.range c).Finite ∧ ∀ y, (∃ d ∈ S.De, y⁻¹ * d.1 * c y ∈ S.U N) ∧ ∀ d ∈ S.De, ∀ k ∈ S.U N, c (d.1 * y * k) = c y
end ShimuraDatum
def IsSemilinearEquivariantAut {G M : Type} [Group G] [Field M] [Algebra ℂ M] (R : Subalgebra ℂ (G → M)) (s : ℂ ≃+* ℂ) (f : R ≃+* R) : Prop :=
  (∀ c φ, f (c • φ) = s c • f φ) ∧ ∀ (w : G) (φ φ' : R), (∀ y, φ'.1 y = φ.1 (y * w)) → ∀ y, (f φ').1 y = (f φ).1 (y * w)
def T0 : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] (S : ShimuraDatum G), S.Ok → ∀ N, (Equivalence fun x x' : ℍ × G => S.LevelEquivalent N x.1 x.2 x'.1 x'.2) ∧ (∃ c, S.IsDoubleCosetRepresentatives N c) ∧ (∀ p H c, S.IsDoubleCosetRepresentatives N c → S.IsHeckeNeighbourSet N p (Set.range c) H → S.IsHeckeNeighbourSet N p Set.univ H) ∧
  ∀ y h, (∀ y' N', Fr (S.ComponentFuchsianGroup N y ⊓ S.ComponentFuchsianGroup N' y')) ∧ (∀ J : Finset ℍ, ∃ d ∈ S.De, ∀ z ∈ J, ¬ S.LevelEquivalent N z y (d.2 • h) y) ∧ (S.IsCMPoint h → (∀ d ∈ S.De, S.IsCMPoint (d.2 • h)) ∧
    (∃ J : Finset G, ∀ t ∈ S.StabilizerCentralizer h, ∃ s ∈ J, s ∈ S.StabilizerCentralizer h ∧ S.LevelEquivalent N h (t * y) h (s * y)) ∧ (∃ k : ℕ, k ≠ 0 ∧ ∀ t ∈ S.StabilizerCentralizer h, S.LevelEquivalent N h (t ^ k * y) h y) ∧
    ∀ t ∈ S.StabilizerCentralizer h, (∀ y', S.LevelEquivalent N h y h y' → S.LevelEquivalent N h (t * y) h (t * y')) ∧ ∀ p u H, S.IsCMPointWithNeighbourElement N p u H h y → S.IsCMPointWithNeighbourElement N p u H h (t * y))
def LA : Prop := ∀ (k : Type) [Field k] (m : ℕ) (W : Submodule k (Fin m → k)), ∃ b : Fin m → Fin m → k, (∀ i, b i ∈ W) ∧ (∀ v ∈ W, v = ∑ i, v i • b i) ∧
  ∀ i j, b j = 0 ∨ b i j = if i = j then 1 else 0
def IsReciprocityMap {G : Type} [Group G] (S : ShimuraDatum G) (h : ℍ) (r : AbsoluteGaloisGroupRationals → G) : Prop := (∀ σ ∈ S.W h, r σ ∈ S.StabilizerCentralizer h) ∧ ∀ N y,
  (∀ σ ∈ S.W h, ∀ σ' ∈ S.W h, S.LevelEquivalent N h (r (σ * σ') * y) h (r σ * r σ' * y)) ∧ IsOpen {σ | σ ∈ S.W h ∧ S.LevelEquivalent N h (r σ * y) h y} ∧
  ∃ n : ℕ, n ≠ 0 ∧ ∀ p u, ∀ σ ∈ S.W h, IsFrobeniusAtValuation₂ p u σ → ¬ p ∣ n → S.LevelEquivalent N h (r σ * y) h (S.pi h u * y)
def PlaceLiesOverIdeal {Ω : Type} [Field Ω] [Algebra ℚ Ω] {K : IntermediateField ℚ Ω} (u : ValuationSubring Ω) (𝔮 : Ideal (𝓞 K)) : Prop :=
  𝔮 ≠ ⊥ ∧ ∀ c : 𝓞 K, u.valuation ((c : K) : Ω) < 1 ↔ c ∈ 𝔮
def RayGaloisCharactersAgree (K : IntermediateField ℚ Qb) (ψ : K.fixingSubgroup →* ℂˣ) (d : Ideal (𝓞 K) → ℂˣ) (𝔪 : Ideal (𝓞 K)) : Prop :=
  IsTotallyComplex K ∧ IsOpen (ψ.ker : Set K.fixingSubgroup) ∧ 𝔪 ≠ ⊥ ∧ IsOfFinOrder d ∧ (∀ 𝔞 𝔟, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → d (𝔞 * 𝔟) = d 𝔞 * d 𝔟) ∧
  (∀ ν, ν ≠ 0 → ν - 1 ∈ 𝔪 → d (Ideal.span {ν}) = 1) ∧ ∃ n : ℕ, n ≠ 0 ∧ ∀ p u (σ : K.fixingSubgroup) 𝔮, IsFrobeniusAtValuation₂ p u σ.1 → ¬ p ∣ n → PlaceLiesOverIdeal u 𝔮 → ψ σ = d 𝔮
def C0 : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] (q : ℕ) (ζ : ℂˣ), IsTotallyComplex K → 2 ≤ q → IsOfFinOrder ζ → ∃ (ψ : _) (d : _) (m : ℕ), q.Coprime m ∧
  RayGaloisCharactersAgree K ψ d (Ideal.span {(m : 𝓞 K)}) ∧ (∀ 𝔮, Ideal.absNorm 𝔮 = q → d 𝔮 = ζ) ∧ ∀ (u : ValuationSubring Qb) (σ : K.fixingSubgroup) (f : ℕ), u.valuation (q : Qb) < 1 →
    (∀ z ∈ u, u.valuation (σ.1 z - z ^ q ^ f) < 1) → ψ σ = ζ ^ f
def C1 : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] (ψ : K.fixingSubgroup →* ℂˣ) (d : Ideal (𝓞 K) → ℂˣ) (𝔪 : Ideal (𝓞 K)), RayGaloisCharactersAgree K ψ d 𝔪 → ∀ (K' : IntermediateField ℚ Qb) [NumberField K'], K ≤ K' → ∃ ψ' d' 𝔪', RayGaloisCharactersAgree K' ψ' d' 𝔪' ∧
  (∀ (σ : K.fixingSubgroup) (σ' : K'.fixingSubgroup), σ.1 = σ'.1 → ψ' σ' = ψ σ) ∧ ∀ u 𝔮 𝔮', PlaceLiesOverIdeal u 𝔮 → PlaceLiesOverIdeal u 𝔮' → (𝔪' ≤ 𝔮' → 𝔪 ≤ 𝔮) ∧ (d 𝔮 = 1 → d' 𝔮' = 1)
def C2 : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (ν : 𝓞 K), (Module.finrank ℚ K).factorial ∣ n → n ≠ 0 → ∃ ν' : 𝓞 K, ν' ≠ 0 ∧ (n : 𝓞 K) ∣ ν' - ν ∧
  ∀ 𝔮 : Ideal (𝓞 K), 𝔮.IsMaximal → ν' ∈ 𝔮 → (n : 𝓞 K) ∉ 𝔮 → (Ideal.absNorm 𝔮).Prime
def AuxiliaryPrimeCharacterProperty (Ω : Type) [Field Ω] [Algebra ℚ Ω] (l : ℕ) : Prop := ∀ (K : IntermediateField ℚ Ω) [NumberField K] (ψ : K.fixingSubgroup →* ℂˣ) (ζ : K) (u : ValuationSubring Ω)
  (𝔮 𝔪 : Ideal (𝓞 K)) (σ : K.fixingSubgroup) (n : ℕ), IsTotallyComplex K → IsOpen (ψ.ker : Set K.fixingSubgroup) → ψ ^ l = 1 → IsPrimitiveRoot ζ l → PlaceLiesOverIdeal u 𝔮 → ¬ 𝔪 ≤ 𝔮 →
  (∀ z, σ.1 z ∈ u ↔ z ∈ u) → ψ σ ≠ 1 → n ≠ 0 → ∃ (ν : 𝓞 K) (p k e : ℕ) (u' : _) (σ' : K.fixingSubgroup) (𝔮' 𝔞 : Ideal (𝓞 K)), ν ≠ 0 ∧ ν - 1 ∈ 𝔪 ∧ IsFrobeniusAtValuation₂ p u' σ'.1 ∧ ¬ p ∣ n ∧
    PlaceLiesOverIdeal u' 𝔮' ∧ ψ σ' ≠ 1 ∧ ¬ l ∣ k ∧ Ideal.span {ν} = 𝔮' ^ k * 𝔮 ^ e * 𝔞 ^ l
structure IndefiniteQuaternionData {L : Type} [Field L] (a b : 𝓞 L) where
  τ : L →+* ℝ
  τ' : L →+* Qb
  s : ℝ
  ok : IsTotallyReal L ∧ (∀ x, (τ' x : ℂ) = τ x) ∧ s ^ 2 = τ a ∧ (∀ σ : L →+* ℝ, σ ≠ τ → σ a < 0 ∧ σ b < 0) ∧
    ∀ x : Fin 4 → 𝓞 L, x 0 ^ 2 - a * x 1 ^ 2 - b * x 2 ^ 2 + a * b * x 3 ^ 2 = 0 → x = 0
section D
variable {L : Type} [Field L] [NumberField L] {a b : 𝓞 L} (q : IndefiniteQuaternionData a b)
abbrev FinitePrime₇ (L : Type) [Field L] := HeightOneSpectrum (𝓞 L)
def nr (y : FiniteAdelicQuaternionAlgebra (a : L) b) : FiniteAdelesOf₂ L := (y * star y).re
def Lo (𝔭 : FinitePrime₇ L) (γ t : FiniteAdelicQuaternionAlgebra (a : L) b) : Prop := ∀ i v, (v = 𝔭 → co (t - γ) i v = 0) ∧ (v ≠ 𝔭 → co (t - 1) i v = 0)
def PlaceLiesOverPrime (u : ValuationSubring Qb) (𝔭 : FinitePrime₇ L) : Prop := ∀ c : 𝓞 L, u.valuation (q.τ' c) < 1 ↔ c ∈ 𝔭.asIdeal
def FixesPointWithAutomorphyFactor (h : ℍ) (γ : (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ) (j : Qb) : Prop := ∃ x g, IsRationalImage q.τ q.s x γ g ∧ g • h = h ∧ (j : ℂ) = mr q.τ b q.s x 1 0 * (h : ℂ) + mr q.τ b q.s x 1 1
def IsReciprocityElementAtPlace (h : ℍ) (u : ValuationSubring Qb) (t : (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ) : Prop := ∃ γ j 𝔭, FixesPointWithAutomorphyFactor q h γ j ∧ PlaceLiesOverPrime q u 𝔭 ∧ IsIntegralQuaternion γ.1 ∧ u.valuation j < 1 ∧
  Valued.v (nr γ.1 𝔭) = WithZero.exp (-1 : ℤ) ∧ Lo 𝔭 γ.1 t.1
def IsQuaternionShimuraDatum (S : ShimuraDatum (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ) : Prop := (∀ z, z ∈ S.Z ↔ ∃ r, z.1 = algebraMap (FiniteAdelesOf₂ L) _ r) ∧ (∀ d, d ∈ S.De ↔ ∃ x γ, IsRationalImage q.τ q.s x γ d.2 ∧ γ⁻¹ * d.1 ∈ S.Z) ∧
  (∀ N y, y ∈ S.V N ↔ IsQuaternionUnitOneModLevel (3 * N) y) ∧ (∀ c, c ∈ S.L ↔ c ∈ q.τ'.range) ∧ ∀ h u, (∃ t, IsReciprocityElementAtPlace q h u t) → IsReciprocityElementAtPlace q h u (S.pi h u)
def LocalCommutingElements (γ : (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ) (𝔭 : FinitePrime₇ L) (ρ : FiniteAdelesOf₂ L) (f : ℤ) : Set (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ := {t | Commute t γ ∧ (∀ i v, v ≠ 𝔭 → co (t.1 - 1) i v = 0) ∧
  (t.1 - 1) * (γ.1 - algebraMap _ _ ρ) = 0 ∧ Valued.v (nr t.1 𝔭) = WithZero.exp (-f)}
def IsCMPointLocalData (h : ℍ) (γ : (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ) (j : Qb) (𝔭 : FinitePrime₇ L) (ρ : FiniteAdelesOf₂ L) (u : ValuationSubring Qb) : Prop := FixesPointWithAutomorphyFactor q h γ j ∧ (j : ℂ).im ≠ 0 ∧
  ∀ c d : L, u.valuation (q.τ' c * j + q.τ' d) < 1 ↔ Valued.v ((algebraMap L _ c * ρ + algebraMap L _ d : FiniteAdelesOf₂ L) 𝔭) < 1
def IsCMFieldEmbedding (S : ShimuraDatum (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ) (h : ℍ) (e : S.E h →+* FiniteAdelicQuaternionAlgebra (a : L) b) : Prop := ∀ γ j, FixesPointWithAutomorphyFactor q h γ j ↔ ∃ hj, γ.1 = e ⟨j, hj⟩
end D
def IsLevelSubgroupSystem {G : Type} [Group G] (V : ℕ+ → Subgroup G) : Prop := (∀ N N', N ∣ N' → V N' ≤ V N ∧ (V N').relIndex (V N) ≠ 0) ∧ (∀ N x, ∃ N', ∀ y ∈ V N', x * y * x⁻¹ ∈ V N) ∧
  (∀ y, (∀ N, y ∈ V N) → y = 1) ∧ ∀ y : ℕ+ → G, (∀ N N', N ∣ N' → (y N)⁻¹ * y N' ∈ V N) → ∃ x, ∀ N, (y N)⁻¹ * x ∈ V N
def I0 : Prop := (∀ (L : Type) [Field L] [NumberField L] (a b : 𝓞 L) (q : IndefiniteQuaternionData a b), ∃ S, IsQuaternionShimuraDatum q S) ∧ Nonempty (IndefiniteQuaternionData (3 : 𝓞 ℚ) (-1))
def I1 : Prop := ∀ (L : Type) [Field L] [NumberField L] (a b : 𝓞 L) (q : IndefiniteQuaternionData a b) (S : ShimuraDatum (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ), IsQuaternionShimuraDatum q S → IsLevelSubgroupSystem S.V ∧ ∀ N, ∀ y ∈ S.V N, y ^ 3 ∈ S.V (3 * N) ∧ ∀ x ∈ S.V 1, x * y * x⁻¹ ∈ S.V N
def L1 : Prop := ∀ (L : Type) [Field L] [NumberField L] (a b : 𝓞 L) (q : IndefiniteQuaternionData a b) (S : ShimuraDatum (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ) [TopologicalSpace (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ], IsQuaternionShimuraDatum q S → S.Ok → ∀ h γ j 𝔭 ρ u, IsCMPointLocalData q h γ j 𝔭 ρ u → S.IsCMPoint h ∧ PlaceLiesOverPrime q u 𝔭 ∧ (∀ f, IsCompact (LocalCommutingElements γ 𝔭 ρ f) ∧ ∀ f', ∀ t ∈ LocalCommutingElements γ 𝔭 ρ f, ∀ t' ∈ LocalCommutingElements γ 𝔭 ρ f', t * t'⁻¹ ∈ LocalCommutingElements γ 𝔭 ρ (f - f')) ∧
  (∀ σ ∈ S.L.fixingSubgroup, (∀ z ∈ u, σ z ∈ u) → σ ∈ S.W h) ∧ (∀ 𝔮 : Ideal (𝓞 (S.E h)), PlaceLiesOverIdeal u 𝔮 → Nat.card (_ ⧸ 𝔮) = Ideal.absNorm 𝔭.asIdeal ∧ ∃ ν ∈ 𝔮, ∃ γ', FixesPointWithAutomorphyFactor q h γ' ((ν : S.E h) : Qb) ∧ Valued.v (nr γ'.1 𝔭) = WithZero.exp (-1 : ℤ)) ∧
  ∀ γ' j' (t : (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ) (c c' : L), FixesPointWithAutomorphyFactor q h γ' j' → Lo 𝔭 γ'.1 t.1 → u.valuation j' = u.valuation (q.τ' c) → nr γ'.1 = algebraMap L _ (c * c') →
    ∃ z ∈ S.Z, z * t ∈ LocalCommutingElements γ 𝔭 ρ (WithZero.log (𝔭.valuation L (c' / c)))
def L2 : Prop := ∀ (L : Type) [Field L] [NumberField L] (a b : 𝓞 L) (q : IndefiniteQuaternionData a b) (S : ShimuraDatum (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ) [TopologicalSpace (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ], IsQuaternionShimuraDatum q S → S.Ok → ∀ N h (χ : S.StabilizerCentralizer h →* ℂˣ) 𝔭 e, S.IsCMPoint h → IsCMFieldEmbedding q S h e → (∀ t : S.StabilizerCentralizer h, S.LevelEquivalent N h t h 1 → χ t = 1) →
  (∀ (ν : 𝓞 (S.E h)) (t : S.StabilizerCentralizer h), Lo 𝔭 (e ν) t.1.1 → Valued.v (nr (e ν) 𝔭) = 1 → χ t = 1) → ∃ (d : Ideal (𝓞 (S.E h)) → ℂˣ) (m : 𝓞 L), m ∉ 𝔭.asIdeal ∧ IsOfFinOrder d ∧
    (∀ 𝔞 𝔟, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → d (𝔞 * 𝔟) = d 𝔞 * d 𝔟) ∧ (∀ ν z : 𝓞 (S.E h), ν ≠ 0 → ((ν : S.E h) : Qb) - 1 = q.τ' m * ((z : S.E h) : Qb) → d (Ideal.span {ν}) = 1) ∧
    ∀ (v : FinitePrime₇ L) (𝔮 : Ideal (𝓞 (S.E h))) (ν : 𝓞 (S.E h)) (t : S.StabilizerCentralizer h) u, m ∉ v.asIdeal → PlaceLiesOverPrime q u v → PlaceLiesOverIdeal u 𝔮 → ν ∈ 𝔮 → Valued.v (nr (e ν) v) = WithZero.exp (-1 : ℤ) → Lo v (e ν) t.1.1 → d 𝔮 = χ t
end PadicSections.G.ShimuraCanonicalModel
