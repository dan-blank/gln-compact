import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalCoefficientSystems
import ForMathlib.Compatibility.Lemmas
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.CompositeField
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import Functoriality.SmallRank.PadicGroups.HyperspecialSubgroups.HermitianMatricesLocalRing
import Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.LocalDivisionRamification
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.CongruenceSubgroupCharacter
import Functoriality.SmallRank.Statements.TensorProductLifting.AlgebraicModularForms
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)
open TensorProductLifting.W (Near chi)

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup

section loc
variable {E : Type} [Field E] [NumberField E] {w u : Pl E} {n : ℕ}
theorem Spread.iso {σ σ' : Rp (AutomorphicComparison.GLv (Fin n) w)} (h : Spread σ) (e : AutomorphicRepresentationsGL.IsIsomorphicRep σ σ') : Spread σ' := by
  obtain ⟨p, ψ, β, S, y, y0, h⟩ := h
  obtain ⟨e, he⟩ := e
  exact ⟨p, ψ, β, S, e y, by simpa using y0, fun g hg => by rw [← he, h g hg, map_smul]⟩

theorem norm_le_norm_iff_valuation_le (x y : Ew E w) : ‖x‖ ≤ ‖y‖ ↔ Valued.v x ≤ Valued.v y := Valued.toNormedField.norm_le_iff

end loc

variable {E : Fld} [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B] {n : ℕ}
  {C : AdConj E} {S : Finset (Pl E)} (Z : Setup n B C S)

theorem sn (N : ReducedNormProperties n E B) (φ : E →+* ℂ) (ψ ψ' : B →+* Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ a, ψ (algebraMap E B a) = Matrix.scalar _ (φ a))
    (h' : ∀ a, ψ' (algebraMap E B a) = Matrix.scalar _ (φ a)) :
    ∃ X : GL (Fin n) ℂ, ∀ b, ψ' b * X = X * ψ b := by
  let _ := φ.toAlgebra
  obtain ⟨Ψ, a⟩ := N.cx φ ψ h
  obtain ⟨Ψ', a'⟩ := N.cx φ ψ' h'
  obtain ⟨X, hX⟩ := inner (Ψ.symm.trans Ψ')
  exact ⟨X, fun b => by
    have := hX (Ψ (1 ⊗ₜ b))
    rwa [AlgEquiv.trans_apply, Ψ.symm_apply_apply, a, a', one_smul, one_smul] at this⟩

noncomputable def complexMatrixEmbedding {w : Pl E} (ψ : Spl B n w) (f : Ew E w →+* ℂ) : B →+* Matrix (Fin n) (Fin n) ℂ :=
  (RingHom.mapMatrix f).comp (ψ.toRingEquiv.toRingHom.comp
    (Algebra.TensorProduct.includeRight (R := E) (A := Ew E w) (B := B)).toRingHom)
theorem complexMatrixEmbedding_algebraMap {w : Pl E} (ψ : Spl B n w) (f : Ew E w →+* ℂ) (a : E) :
    complexMatrixEmbedding ψ f (algebraMap E B a) = Matrix.scalar _ (f (algebraMap E _ a)) := by
  have : (1 : Ew E w) ⊗ₜ[E] algebraMap E B a = algebraMap (Ew E w) _ (algebraMap E _ a) := by
    simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.TensorProduct.one_def]
  change (ψ (1 ⊗ₜ _)).map f = _
  rw [this, ψ.commutes]
  ext i j
  simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, apply_ite f]
variable (T : Finset (Pl E)) (hT : ∀ w ∈ T, w ∉ S) (p : ∀ w, Ew E w) (hp : ∀ w ∈ T, ‖p w‖ < 1)
theorem iw_eq_one_iff_prG_eq_one {w : Pl E} (ψ : Spl B n w) {g : FiniteAdelicUnitaryGroup₄ B C} : splitPlaceProjection C ψ g = 1 ↔ prG C w g = 1 := by
  refine ⟨fun h => Units.ext (ψ.injective ?_), fun h => by simp [splitPlaceProjection, h]⟩
  rw [Units.val_one, map_one]; exact congrArg Units.val h

end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)
open TensorProductLifting.W (Near chi)

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup

variable {k : Fld} [NumberField k] [IsCMField k]
  {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B] [FiniteDimensional k B] {n : ℕ}
  {C : AdConj k} {S : Finset (Pl k)} {l' : ℕ} [Fact l'.Prime] (Z : Setup n B C S) {ι' : Ql l' ≃+* ℂ}
  {c : Coef B n C S l'}

variable (T : Finset (Pl k)) (hT : ∀ w ∈ T, w ∉ S) (p : ∀ w, Ew k w) (hp : ∀ w ∈ T, ‖p w‖ < 1)
  (ψ : ∀ w, AddChar (Ew k w) ℂ) (β : ∀ w, Fin n → Ew k w) (hs : ∀ w ∈ T, TensorProductLifting.W.Setup (p w) (ψ w) (β w))
variable (hc : ∀ w ∈ T, conjPlace k w ≠ w ∧ conjPlace k w ∉ T) {ι : Type} [Fintype ι] [DecidableEq ι]
  {τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix ι ι ℂ} {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → ι → ℂ)}
omit [Fact l'.Prime] in
theorem iso_fin {Γ ι : Type} [Group Γ] [TopologicalSpace Γ] [Fintype ι] [DecidableEq ι] {Δ J : Subgroup Γ}
    (τ : Γ →* Matrix ι ι ℂ) (η : J →* ℂˣ)
    (fc : ∃ X : Finset Γ, ∀ x, ∃ γ ∈ Δ, ∃ a ∈ X, ∃ k ∈ J, x = γ * a * k) :
    FiniteDimensional ℂ (SmoothAlgebraicForms Δ τ ⊓ Iso' (act τ) J η :) := by
  obtain ⟨X, hX⟩ := fc
  let r : (SmoothAlgebraicForms Δ τ ⊓ Iso' (act τ) J η :) →ₗ[ℂ] (X → ι → ℂ) :=
    ⟨⟨fun f a => f.1 a, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine FiniteDimensional.of_injective r ((injective_iff_map_eq_zero r).2 fun f hf => ?_)
  refine Subtype.ext (funext fun x => ?_)
  obtain ⟨γ, h1, a, h2, k, h3, rfl⟩ := hX x
  have := congrFun (f.2.2 ⟨k, h3⟩⁻¹) (γ * a * k)
  change τ k⁻¹ *ᵥ f.1 (γ * a * k * k⁻¹) = (η ⟨k, h3⟩⁻¹ : ℂ) • f.1 _ at this
  rw [mul_inv_cancel_right, smoothAlgebraicForms_left_invariant f.2.1 γ h1, show f.1 a = 0 from congrFun hf ⟨a, h2⟩,
    Matrix.mulVec_zero] at this
  exact (smul_eq_zero.1 this.symm).resolve_left (Units.ne_zero _)

end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)
open TensorProductLifting.W (Near chi)

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup

variable {k : Fld} [NumberField k] [IsCMField k]
  {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B] [FiniteDimensional k B] {n : ℕ}
  {C : AdConj k} {S : Finset (Pl k)} {l' : ℕ} [Fact l'.Prime] (Z : Setup n B C S) {ι' : Ql l' ≃+* ℂ}
  {c : Coef B n C S l'} {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ)

theorem continuous_highestWeightRep_entry {d : ℕ} {a} {ξ : GL (Fin n) ℂ →* Mat d ℂ} (h : IsHighestWeightRep a ξ) {X : Type} [TopologicalSpace X]
    (G : X → GL (Fin n) (Ql l)) (cv : Continuous fun x => (G x).val) (i j) : Continuous fun x =>
      ι.symm (ξ (Matrix.GeneralLinearGroup.map ι.toRingHom (G x)) i j) := by
  obtain ⟨⟨N, P, hP⟩, -⟩ := h
  have : ∀ g : GL (Fin n) (Ql l), ι.symm (ξ (Matrix.GeneralLinearGroup.map ι.toRingHom g) i j) =
      MvPolynomial.eval (fun q : Fin n × Fin n => g.val q.1 q.2)
        (MvPolynomial.map ι.symm.toRingHom (P i j)) / g.val.det ^ N := fun g => by
    rw [eq_div_iff (pow_ne_zero _ g.det_ne_zero)]
    apply ι.injective
    have h1 := hP (Matrix.GeneralLinearGroup.map ι.toRingHom g) i j
    have h2 : ι g.val.det = (Matrix.GeneralLinearGroup.map ι.toRingHom g).val.det :=
      RingHom.map_det ι.toRingHom g.val
    rw [map_mul, map_pow, h2, RingEquiv.apply_symm_apply, h1, MvPolynomial.eval_map]
    refine ((MvPolynomial.eval₂_comp_left ι.toRingHom _ _ _).trans ?_).symm
    rw [show ι.toRingHom.comp ι.symm.toRingHom = RingHom.id ℂ from RingHom.ext ι.apply_symm_apply]
    rfl
  have c1 : Continuous fun x => fun q : Fin n × Fin n => (G x).val q.1 q.2 :=
    continuous_pi fun q => cv.matrix_elem q.1 q.2
  have c2 := (MvPolynomial.continuous_eval (MvPolynomial.map ι.symm.toRingHom (P i j))).comp c1
  exact (c2.div (cv.matrix_det.pow N) fun g => pow_ne_zero _ (G g).det_ne_zero).congr fun x => (this _).symm

noncomputable def Setup.me (T₀ : Set (Pl k)) (h : ∀ w ∈ T₀, conjPlace k w ∈ T₀) :
    TrivialComponentsSubgroup B C T₀ × TrivialComponentsSubgroup B C T₀ᶜ ≃* FiniteAdelicUnitaryGroup₄ B C :=
  MulEquiv.ofBijective ((TrivialComponentsSubgroup B C T₀).subtype.noncommCoprod (TrivialComponentsSubgroup B C T₀ᶜ).subtype fun a b =>
    Z.H.comm fun w => (em (w ∈ T₀)).imp (mem_trivialComponentsSubgroup_iff.1 a.2 w) (mem_trivialComponentsSubgroup_iff.1 b.2 w)) ⟨by
      rw [injective_iff_map_eq_one]
      rintro ⟨a, b⟩ e
      change a.1 * b.1 = 1 at e
      have : a.1 = 1 := Z.H.ext_unitaryComponent fun w => by
        by_cases h : w ∈ T₀
        · rw [mem_trivialComponentsSubgroup_iff.1 a.2 w h, map_one]
        · have := congrArg (prG C w) e
          rwa [map_mul, mem_trivialComponentsSubgroup_iff.1 b.2 w h, mul_one] at this
      rw [this, one_mul] at e
      exact Prod.ext (Subtype.ext this) (Subtype.ext e), fun g => by
      obtain ⟨a, h1, h2⟩ := Z.H.dec T₀ h g
      exact ⟨(⟨g * a⁻¹, mem_trivialComponentsSubgroup_iff.2 fun w hw => by simp [h1 w hw]⟩, ⟨a, mem_trivialComponentsSubgroup_iff.2 h2⟩), inv_mul_cancel_right g a⟩⟩
end DefiniteUnitaryGroup
end
