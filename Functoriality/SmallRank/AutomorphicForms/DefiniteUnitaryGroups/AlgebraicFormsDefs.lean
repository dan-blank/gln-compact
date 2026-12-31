import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Functoriality.SmallRank.AutomorphicForms.Definitions.LocalLanglands
section

open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement Polynomial
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat)

namespace DefiniteUnitaryGroup
section forms
variable {Γ : Type} [Group Γ] {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def piHom {J : Type} [Fintype J] [DecidableEq J] {d : J → ℕ} (τ : ∀ j, Γ →* Mat (d j) ℂ) :
    Γ →* Matrix (∀ j, Fin (d j)) (∀ j, Fin (d j)) ℂ where
  toFun g := Matrix.of fun a b => ∏ j, τ j g (a j) (b j)
  map_one' := by
    ext a b
    by_cases h : a = b
    · subst h; simp
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
      simp only [map_one, Matrix.of_apply, Matrix.one_apply_ne h]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)
  map_mul' g h := by
    ext a b
    simp only [map_mul, Matrix.of_apply, Matrix.mul_apply, Finset.prod_univ_sum,
      Fintype.piFinset_univ, Finset.prod_mul_distrib]

noncomputable def act (τ : Γ →* Matrix ι ι ℂ) : Representation ℂ Γ (Γ → ι → ℂ) where
  toFun g :=
    { toFun := fun f h => τ g *ᵥ f (h * g)
      map_add' := fun f f' => by ext h; simp [Matrix.mulVec_add]
      map_smul' := fun c f => by ext h; simp [Matrix.mulVec_smul] }
  map_one' := by ext f h; simp
  map_mul' g g' := by ext f h; simp [mul_assoc]

variable [TopologicalSpace Γ]
noncomputable def SmoothAlgebraicForms (Δ : Subgroup Γ) (τ : Γ →* Matrix ι ι ℂ) : Submodule ℂ (Γ → ι → ℂ) :=
  Submodule.span ℂ {f | (∀ γ ∈ Δ, ∀ x, f (γ * x) = f x) ∧ ∃ V : Subgroup Γ, IsOpen (V : Set Γ) ∧
    IsCompact (V : Set Γ) ∧ ∀ u ∈ V, act τ u f = f}

def Const (Δ : Subgroup Γ) (τ : Γ →* Matrix ι ι ℂ) (π : Submodule ℂ (Γ → ι → ℂ)) : Prop :=
  π ≤ SmoothAlgebraicForms Δ τ ∧ π ≠ ⊥ ∧ (∀ g, ∀ f ∈ π, act τ g f ∈ π) ∧
    ∀ π' ≤ π, (∀ g, ∀ f ∈ π', act τ g f ∈ π') → π' = ⊥ ∨ π' = π

omit [TopologicalSpace Γ] in
def HasNonzeroFixedVector (τ : Γ →* Matrix ι ι ℂ) (π : Submodule ℂ (Γ → ι → ℂ)) (H : Set Γ) : Prop :=
  ∃ f ∈ π, f ≠ 0 ∧ ∀ u ∈ H, act τ u f = f
end forms

def IsHighestWeightRep {n d : ℕ} (a : Fin n → ℤ) (ξ : GL (Fin n) ℂ →* Mat d ℂ) : Prop :=
  (∃ (N : ℕ) (P : Fin d → Fin d → MvPolynomial (Fin n × Fin n) ℂ), ∀ g i j,
    ξ g i j * g.val.det ^ N = MvPolynomial.eval (fun p => g.val p.1 p.2) (P i j)) ∧
  WeilDeligneTheory.Irred ξ ∧ ∃ v ≠ 0, ∀ b : GL (Fin n) ℂ, b.val.BlockTriangular id →
    ξ b *ᵥ v = (∏ i, b.val i i ^ a i) • v

section chars
variable {H : Type} [Group H] [TopologicalSpace H]
def HasChar (σ : Rp H) (g : H) (c : ℂ) : Prop := ∃ N ∈ 𝓝 (1 : H), ∀ J : Subgroup H, IsOpen (J : Set H) →
  IsCompact (J : Set H) → (J : Set H) ⊆ N →
  FiniteDimensional ℂ (Representation.invariants (σ.π.comp J.subtype)) ∧
  ∃ T : Module.End ℂ (Representation.invariants (σ.π.comp J.subtype)), LinearMap.trace ℂ _ T = c ∧
    ∀ x, (T x : σ.Y) - σ.π g x ∈ Submodule.span ℂ {z | ∃ k ∈ J, ∃ y, z = σ.π k y - y}
end chars

section loc
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ}
def EssSq (σ : Rp (AutomorphicComparison.GLv (Fin n) w)) : Prop :=
  ∃ (δ : SymplecticTransfer.SqInt w (Fin n)) (x : ℝ), AutomorphicRepresentationsGL.IsIsomorphicRep σ ((AutomorphicComparison.squareIntegrableRep δ).tw x)
def IsUnramifiedTwist (σ σ' : Rp (AutomorphicComparison.GLv (Fin n) w)) : Prop :=
  ∃ χ : (Ew E w)ˣ →* ℂˣ, (∀ u : (Ew E w)ˣ, Valued.v (u : Ew E w) = 1 → χ u = 1) ∧
    AutomorphicRepresentationsGL.IsIsomorphicRep σ (AutomorphicRepresentationsGL.twC σ' (χ.comp Matrix.GeneralLinearGroup.det))
variable {D : Type} [Ring D] [Algebra (Ew E w) D] [Module.Free (Ew E w) D] [Module.Finite (Ew E w) D]
def Match (g : AutomorphicComparison.GLv (Fin n) w) (g' : Dˣ) : Prop :=
  g.val.charpoly.Separable ∧ IsPrd n (Ew E w) (g' : D) g.val.charpoly
end loc

section glob
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] {n : ℕ}
abbrev Spl (B : Type) [DivisionRing B] [Algebra E B] (n : ℕ) (w : Pl E) : Type :=
  LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w)
noncomputable def splitPlaceProjection (C : AdConj E) {w : Pl E} (ψ : Spl B n w) : FiniteAdelicUnitaryGroup₄ B C →* GL (Fin n) (Ew E w) :=
  (Units.map ψ.toRingEquiv.toRingHom.toMonoidHom).comp (prG C w)
def Comp {C : AdConj E} {ι : Type} [Fintype ι] [DecidableEq ι] (τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix ι ι ℂ)
    (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → ι → ℂ)) {w : Pl E} (ψ : Spl B n w) (σ : Rp (AutomorphicComparison.GLv (Fin n) w)) : Prop :=
  σ.Good ∧ ∃ φ : σ.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → ι → ℂ), φ ≠ 0 ∧ (∀ y, φ y ∈ π) ∧
    ∀ g ∈ LocalUnitarySubgroup₂ B C w, ∀ y, φ (σ.π (splitPlaceProjection C ψ g) y) = act τ g (φ y)

structure Coef (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] (n : ℕ)
    (C : AdConj E) (S : Finset (Pl E)) (l : ℕ) [Fact l.Prime] where
  St : Finset (Pl E)
  St_spec : ∀ w, w ∈ S ↔ w ∈ St ∨ conjPlace E w ∈ St
  St_disj : ∀ w ∈ St, conjPlace E w ∉ St
  Sl : Set (Pl E)
  Sl_spec : ∀ w : Pl E, (l : 𝓞 E) ∈ w.asIdeal ↔ w ∈ Sl ∨ conjPlace E w ∈ Sl
  Sl_disj : ∀ w ∈ Sl, conjPlace E w ∉ Sl
  pl : (E →+* Ql l) → Pl E
  ext : ∀ τ, Ew E (pl τ) →+* Ql l
  ext_cont : ∀ τ, Continuous (ext τ)
  ext_eq : ∀ τ x, ext τ (algebraMap E _ x) = τ x
  sp : ∀ τ, Spl B n (pl τ)
  a : (E →+* Ql l) → Fin n → ℤ
  a_anti : ∀ τ, Antitone (a τ)
  a_conj : ∀ τ i, a (τ.comp (starRingEnd E)) i = -a τ i.rev
  da : (E →+* Ql l) → ℕ
  ξ : ∀ τ, GL (Fin n) ℂ →* Mat (da τ) ℂ
  hw : ∀ τ, IsHighestWeightRep (a τ) (ξ τ)
  dρ : Pl E → ℕ
  ρ : ∀ w, FiniteAdelicUnitaryGroup₄ B C →* Mat (dρ w) (Ol l)
  ρ_loc : ∀ w ∈ St, ∀ g, prG C w g = 1 → ρ w g = 1
  ρ_open : ∀ w ∈ St, IsOpen {g | ρ w g = 1}
  ρ_irr : ∀ w ∈ St, WeilDeligneTheory.Irred ((RingHom.mapMatrix (algebraMap (Ol l) (Ql l))).toMonoidHom.comp (ρ w))

variable {C : AdConj E} {S : Finset (Pl E)} {l : ℕ} [Fact l.Prime] (c : Coef B n C S l) (ι : Ql l ≃+* ℂ)
abbrev Coef.J : Type := {τ : E →+* Ql l // c.pl τ ∈ c.Sl} ⊕ c.St
def Coef.d : c.J → ℕ
  | .inl τ => c.da τ.1
  | .inr w => c.dρ w.1
noncomputable def Coef.ρC (w : Pl E) : FiniteAdelicUnitaryGroup₄ B C →* Mat (c.dρ w) ℂ :=
  (RingHom.mapMatrix (ι.toRingHom.comp (algebraMap (Ol l) (Ql l)))).toMonoidHom.comp (c.ρ w)
noncomputable def Coef.fac : ∀ j : c.J, FiniteAdelicUnitaryGroup₄ B C →* Mat (c.d j) ℂ
  | .inl τ => (c.ξ τ.1).comp ((Matrix.GeneralLinearGroup.map (ι.toRingHom.comp (c.ext τ.1))).comp
      (splitPlaceProjection C (c.sp τ.1)))
  | .inr w => c.ρC ι w.1
noncomputable def Coef.τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix (∀ j, Fin (c.d j)) (∀ j, Fin (c.d j)) ℂ := piHom (c.fac ι)
def Coef.IsCh (u w : Pl E) (θ : (LocalAlgebraAt B w)ˣ → ℂ) : Prop := ∀ g, θ (prG C w g) = (c.ρC ι u g⁻¹).trace
noncomputable def Coef.wt (τ : E →+* ℂ) : Fin n → ℤ := c.a (ι.symm.toRingHom.comp τ)
end glob
end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement Polynomial
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)

namespace DefiniteUnitaryGroup

def IsConjugateRep {H : Type} [Group H] (s : ℂ ≃+* ℂ) (σ σ' : Rp H) : Prop :=
  ∃ e : σ.Y ≃+ σ'.Y, (∀ (z : ℂ) y, e (z • y) = s z • e y) ∧ ∀ g y, e (σ.π g y) = σ'.π g (e y)

def HenniartGaloisEquivariance : Prop := ∀ (x : Pt) (n : ℕ) (s : ℂ ≃+* ℂ) (π σ σ' π' : Rp (AutomorphicComparison.GLv (Fin n) x.v)), 0 < n →
  π.Good → AutomorphicRepresentationsGL.SCusp π → IsConjugateRep s π π' → σ = π.tw ((1 - (n : ℂ)) / 2) → σ' = π'.tw ((1 - (n : ℂ)) / 2) →
  ∀ g, WeilDeligneTheory.chP x (AutomorphicRepresentationsGL.rec' x _ σ') g = s (WeilDeligneTheory.chP x (AutomorphicRepresentationsGL.rec' x _ σ) g)

section
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k]
  {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B] [FiniteDimensional k B] {n : ℕ}
  {C : AdConj k} {S : Finset (Pl k)} {l : ℕ} [Fact l.Prime] (c : Coef B n C S l) (ι : Ql l ≃+* ℂ)
abbrev pt (w : Pl k) (P : Ideal CharactersWithLocalConditions.Zb) (hP : P.IsMaximal) (ho : P.under (𝓞 k) = w.asIdeal) : Pt :=
  ⟨k, inferInstance, w, P, hP, ho⟩

end

end DefiniteUnitaryGroup
end
