import ArtinConjecture.GaloisFields.Statements.ZetaTower.ZetaOperator
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology ArtinSoluble ArtinSoluble.Z Polynomial Pointwise
open scoped Classical
noncomputable section
namespace ArtinGalois.ZZ
open ArtinGalois.Z
def ForallPadicBases (P : ∀ (p : ℕ) [Fact p.Prime], Base p → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (B : Base p), (∀ z : ℂ_[p], z ∈ B.ι.range ↔ ∃ x : PadicAlgCl p, z = x) → P p B
def Same (π π' : Form) : Prop := π.IsConj 1 π'
def IsDual (π π' : Form) : Prop := π'.G = π.G ∧
  ∀ᶠ v in almostAll, ∃ a, π.euler (π.pl v) = ofRoots a ∧ π'.euler (π'.pl v) = ofRoots (a.map (·⁻¹))
def epsF (π : Form) (w : RamanujanSelberg.Pl π.K) : ℂ → ℂ := Classical.epsilon fun e => ∃ a ε r V Φ ψ, LocalCorrespondence.IsLocalLanglandsData a ε r ∧ π.IsPar w V ∧
  LocalCorrespondence.LF.deg Φ = -1 ∧ IsStdPsi w ψ ∧ ∀ s : ℂ, e s = V.eps ε Φ ψ (s + π.x)
def IsOverTotallyComplexField (π : Form) : Prop := ∀ g : GQ, g * Qb.conj * g⁻¹ ∉ π.G
def IsType (G : Subgroup GQ) (Φ : Set GQ) : Prop := (∀ g, g ∈ Φ ↔ Qb.conj * g ∉ Φ) ∧ ∀ g ∈ Φ, ∀ h ∈ G, g * h ∈ Φ
def gamInf (π : Form) (Φ : Set GQ) (s : ℂ) : ℂ := ∏ᶠ (σ : GQ ⧸ π.G) (_ : σ.out ∈ Φ),
  (∏ k ∈ π.wt σ.out, Complex.I ^ k / Complex.Gammaℂ (s + k)) *
    ∏ k ∈ π.wt (Qb.conj * σ.out), Complex.I ^ (-k) * Complex.Gammaℂ (1 - s - k)

def ClassEx : Prop := ForallPadicBases fun p _ B => ∀ star (Mx : Set QPlace) (G : Geo B star Mx) (π : Form), G.Has π →
  (∀ v ∈ Mx, π.Unr v) → (∀ g ∈ G.G, ∀ v ∈ Mx, g • v ∈ Mx) → (G.S \ Mx).Nonempty →
  ∃ (rk : ℕ → ℕ) (D : Lev ({ G with rk := rk } : Geo B star Mx)) (y : D.R →+* ℂ_[p]), D.nb = 1 ∧ D.OccursInComplex (RingHom.id _) y π
def Clozel : Prop := ∀ (π : Form) (a : ℂ ≃+* ℂ), IsOverTotallyComplexField π → ∃ π' : Form, π'.G = π.G ∧
  (∀ v, π.Unr v → π'.Unr v ∧ π'.euler (π'.pl v) = (π.euler (π.pl v)).map a.toRingHom) ∧
  ∀ g g' : GQ, (∀ x, Qb.toC (g' x) = a (Qb.toC (g x))) → π'.wt g' = π.wt g
def CriticalFormFunctionalEquation : Prop := ∀ (π π' : Form) (Φ : Set GQ) (S : Set QPlace), IsType π.G Φ → π.Critical Φ → IsDual π π' →
  IsFinitePlaceSet π.G S → π.IsBracket S ∅ (π.bracket S ∅) ∧ π'.IsBracket S ∅ (π'.bracket S ∅) ∧
  (∀ᶠ w in cofinite, epsF π w = 1) ∧ ∃ Z : Set ℂ, Z.Countable ∧ ∀ s ∉ Z, π.bracket S ∅ s =
    gamInf π Φ s * (∏ᶠ w ∈ π.pl '' S, π.gamma w s) * (∏ᶠ w ∈ (π.pl '' S)ᶜ, epsF π w s) * π'.bracket S ∅ (1 - s)

def LocWell : Prop := (∀ (π : Form) w, IsOverTotallyComplexField π → ∃ (V V' : LocalCorrespondence.WD (LocalCorrespondence.lf w) π.f.n) (Φ : (LocalCorrespondence.lf w).W), π.IsPar w V ∧ V.IsDual V' ∧
    LocalCorrespondence.LF.deg Φ = -1 ∧ (π.euler w).coeff 0 = 1 ∧ (π.euler w).natDegree ≤ π.N ∧
    (∀ s : ℂ, (π.euler w).eval (((LocalCorrespondence.lf w).q : ℂ) ^ (-s)) = V.WeilDeligneLFactorInv Φ (s + π.x)) ∧
    (∀ s, π.gamma w s = epsF π w s * V.WeilDeligneLFactorInv Φ (s + π.x) / V'.WeilDeligneLFactorInv Φ (1 - (s + π.x))) ∧
    ∃ (c : ℂ) (m : ℤ), c ≠ 0 ∧ ∀ s, epsF π w s = c * ((LocalCorrespondence.lf w).q : ℂ) ^ (-(m * s))) ∧
  (∀ (π : Form) w, (π.euler w).natDegree ≤ π.N) ∧ (∀ π : Form, IsOverTotallyComplexField π → ∀ᶠ v in almostAll, π.Unr v) ∧ ∀ (π π' : Form) (a : GQ), IsOverTotallyComplexField π → π.IsConj a π' → (∀ g, π'.wt g = π.wt (g * a)) ∧ π'.N = π.N ∧ ∀ v,
    π'.euler (π'.pl (a • v)) = π.euler (π.pl v) ∧ π'.gamma (π'.pl (a • v)) = π.gamma (π.pl v) ∧
    epsF π' (π'.pl (a • v)) = epsF π (π.pl v) ∧ (π'.Unr (a • v) ↔ π.Unr v)
def TwEx : Prop := ForallPadicBases fun p _ B => ∀ π : Form, π.G ≤ B.E →
  (∀ (α : Form) χ, α.G = π.G → α.IsPadicAvatar B.ι χ → ∃ π', π.IsTwist B.ι χ π' ∧
    ∀ g, ∀ a ∈ α.wt g, π'.wt g = (π.wt g).image (· + a)) ∧
  (∃ π', IsDual π π' ∧ ∀ g, π'.wt g = (π.wt g).image (-·)) ∧ (∀ a, ∃ π', π.IsConj a π') ∧
  (∃ (α : Form) (ω : GQ → ℂ_[p]), IsCC B.ι π ω ∧ α.G = π.G ∧ α.IsPadicAvatar B.ι ω ∧ ∀ g, α.wt g = {∑ k ∈ π.wt g, k}) ∧
  (∀ χ : GQ → ℂ_[p], IsChar π.G Set.univ χ → (∃ n, 0 < n ∧ ∀ g ∈ π.G, χ g ^ n = 1) → ∃ α : Form, α.G = π.G ∧ α.IsPadicAvatar B.ι χ ∧
    ∀ g, α.wt g = {0}) ∧
  (∃ α : Form, α.G = π.G ∧ α.IsPadicAvatar B.ι (eps p) ∧ ∀ g, α.wt g = {1}) ∧ (π.N = 1 → ∃ χ, π.IsPadicAvatar B.ι χ) ∧
  ∀ χ (K₁ : IntermediateField ℚ Qb) [NumberField K₁], π.IsPadicAvatar B.ι χ → K₁.fixingSubgroup ≤ π.G →
    ∃ α : Form, α.G = K₁.fixingSubgroup ∧ α.IsPadicAvatar B.ι χ ∧ α.wt = π.wt
def AvatarLocalAgreement : Prop := ForallPadicBases fun p _ B => ∀ (α : Form) χ (v : QPlace), α.G ≤ B.E → α.IsPadicAvatar B.ι χ → v.char ≠ p →
  α.IsSumAt B.ι v fun _ : Unit => χ
def LamEx : Prop := ForallPadicBases fun p _ B => ∀ (K : IntermediateField ℚ Qb) [NumberField K] (M : OpenSubgroup GQ) (a : GQ → ℤ) (c : ℤ),
  K.fixingSubgroup ≤ M → M ≤ B.E → (∀ g : GQ, Qb.conj⁻¹ * (g * Qb.conj * g⁻¹) ∈ M) → (∀ g, ∀ h ∈ M, a (g * h) = a g) →
  (∀ g, a g + a (Qb.conj * g) = c) → ∃ (α : Form) (χ : GQ → ℂ_[p]), α.G = K.fixingSubgroup ∧ α.IsPadicAvatar B.ι χ ∧
    IsChar α.G {v | v.char = p} χ ∧ ∀ g, α.wt g = {a g}
def Dens : Prop := TwEx → LamEx → ForallPadicBases fun p _ B => ∀ star (π : Form) S T, π.G ≤ B.E → B.IsModulus star π.G S T →
  ∀ (θ : (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (M : ℝ), (∀ f, IsFn π.G S f → ∀ r : ℝ, (∀ g ∈ π.G, ‖f g‖ ≤ r) → ‖θ f‖ ≤ M * r) →
  (∀ χ π', IsChar π.G S χ → π.IsTwist B.ι χ π' → π'.Critical (B.type star) → θ χ = 0) → ∀ f, IsFn π.G S f → θ f = 0
def LatEx : Prop := ForallPadicBases fun p _ B => ∀ (K : IntermediateField ℚ Qb) [NumberField K] (N : ℕ) (k : (K →+* ℂ) → Fin N → ℤ)
  (O : Subring ℂ_[p]), Odd N → IsO O → (∀ σ, StrictAnti (k σ)) → (∀ s : ℂ_[p] ≃+* ℂ_[p], Continuous s → (∀ x ∈ O, s x = x) →
    ∀ σ σ' : K →+* ℂ, (∀ x, B.ι (σ' x) = s (B.ι (σ x))) → k σ' = k σ) →
  (∃ (nd : ℕ) (V : FiniteAdelicGeneralLinear₂ K N → Matrix (Fin nd) (Fin nd) ℂ_[p]), IsLat B.ι k O V) ∧
  ∀ (F : Flip B) res, IsRes B.ι res → K.fixingSubgroup ≤ F.k → ∃ (l : LocDat p) (h : l.N = N) (g : Fin l.n → GQ) (nd : ℕ)
    (V : FiniteAdelicGeneralLinear₂ K N → Matrix (Fin nd) (Fin nd) ℂ_[p]), IsLat B.ι k O V ∧ IsLoc F res K l (h ▸ k) O (h ▸ V) g
def HeckePolynomialsCoprime : Prop := LocWell → ForallPadicBases fun p _ B => ∀ (π : Form) (v : QPlace), π.G ≤ B.E → v.char ≠ p →
  ∃ (Hd : ℂ[X]) (m : ℕ), IsCoprime (π.euler (π.pl v)) Hd ∧ IsCoprime (π.euler (π.pl v)) X ∧
    ∀ χ π' φ (z : ℂ), π.IsTwist B.ι χ π' → (∀ i ∈ π.G, i ∈ v.I → χ i = 1) → IsFrob π.G v φ → B.ι z = χ φ →
      π'.euler (π'.pl v) = (π.euler (π.pl v)).comp (C z * X) ∧ ∃ c : ℝ, ∀ s : ℂ, c < s.re →
        let y := z * ((LocalCorrespondence.lf (π.pl v)).q : ℂ) ^ (-s)
        (π.euler (π.pl v)).eval y * (π'.gamma (π'.pl v) s)⁻¹ * y ^ m = Hd.eval y
def InductionBaseChangeExact : Prop := LocWell → TwEx → LamEx → CriticalFormFunctionalEquation → ForallPadicBases fun p _ B => ∀ (G G₁ : Subgroup GQ) (v : QPlace), G₁ ≤ G →
  G ≤ B.E → ∃ u : ℂ, u ^ 4 = 1 ∧ ((∀ g ∈ G, ∀ h ∈ G₁, g * h * g⁻¹ ∈ G₁) → Odd (G₁.relIndex G) → u = 1) ∧
  ∀ (π π₁ : Form) (s : Finset QPlace), π.G = G → π₁.G = G₁ → Set.BijOn π₁.pl s (π₁.pl '' {w | π.pl w = π.pl v}) →
    (π.IsInd π₁ → π.euler (π.pl v) = ∏ w ∈ s, (π₁.euler (π₁.pl w)).comp (X ^ (resDeg G₁ w / resDeg G w)) ∧
      ∃ Z : Set ℂ, Z.Countable ∧ ∀ z ∉ Z, π.gamma (π.pl v) z = u ^ π₁.N * ∏ w ∈ s, π₁.gamma (π₁.pl w) z) ∧
    (π.IsBC π₁ → ∀ (I : Type) [Fintype I] (α : I → GQ → ℂ_[p]) (π' : I → Form), Fintype.card I = G₁.relIndex G →
      (∀ i, IsChar G Set.univ (α i) ∧ ∀ g ∈ G₁, α i g = 1) → (∀ i j, i ≠ j → ∃ g ∈ G, α i g ≠ α j g) →
      (∀ i, π.IsTwist B.ι (α i) (π' i)) → (∀ g, π₁.wt g = π.wt g) ∧
      ∏ i, (π' i).euler ((π' i).pl v) = ∏ w ∈ s, (π₁.euler (π₁.pl w)).comp (X ^ (resDeg G₁ w / resDeg G w)) ∧
      ∃ Z : Set ℂ, Z.Countable ∧ ∀ z ∉ Z,
        ∏ i, (π' i).gamma ((π' i).pl v) z = u ^ π.N * ∏ w ∈ s, π₁.gamma (π₁.pl w) z)
end ArtinGalois.ZZ
