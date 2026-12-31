import Functoriality.SmallRank.AutomorphicForms.Temperedness.CommutingEndomorphismGrowth
import Functoriality.SmallRank.Statements.CuspForms.FunctionForm
import Functoriality.SmallRank.PadicGroups.TemperedGL2.InvariantForm
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open NumberField.InfinitePlace.Completion
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
def StrongMultiplicityOneSatake : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π π' : Cusp K (Fin n)), 0 < n →
  (∀ᶠ v in cofinite, satR π v = satR π' v) → ∀ v, IsIsomorphicRep (π.loc v) (π'.loc v) ∧ ((π.loc v).Sph ↔ (π'.loc v).Sph) ∧ satR π v = satR π' v
def Cpt {k : Type} [Field k] [TopologicalSpace k] {n : ℕ} (c : GL (Fin n) k → ℂ) : Prop :=
  HasCompactSupport fun x : (GeneralLinearGroup.det : GL (Fin n) k →* kˣ).ker => c x.1
def IsInvariantInnerProduct₂ {H : Type} [Group H] (ρ : Rp H) (B : ρ.Y →ₗ[ℂ] ρ.Y →ₗ⋆[ℂ] ℂ) : Prop := (∀ g a b, B (ρ.π g a) (ρ.π g b) = B a b) ∧
  (∀ a b, B a b = conj (B b a)) ∧ ∀ a, a ≠ 0 → 0 < (B a a).re
def CasselmanCriterionConverse : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (v : Pl K) (ρ : Rp (GLv (Fin n) v)) B, ρ.Good → SymplecticTransfer.Admis ρ.π →
  IsInvariantInnerProduct₂ ρ B → ((∀ y y', L2e fun h => B (ρ.π h y) y') → CasselmanExponentBound₂ ρ) ∧ ((∀ y y', Cpt fun h => B (ρ.π h y) y') → AutomorphicRepresentationsGL.SCusp ρ)
def FormCoefficientToAllCoefficients : Prop := StrongMultiplicityOneSatake → ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (ψ : G K n → ℂ) (π : Cusp K (Fin n)) (v : Pl K)
  (μ : Measure (G K n ⧸ RationalTimesCentre K n)), 0 < n → IsCuspForm ψ → (∀ᶠ u in cofinite, Sat u ψ (satR π u)) → IsProbabilityMeasure μ →
  SMulInvariantMeasure (G K n) _ μ → SymplecticTransfer.Admis (π.loc v).π ∧ ∃ B, IsInvariantInnerProduct₂ (π.loc v) B ∧
    ((L2e fun h => ∫ y, ψ (y.out⁻¹ * finitePlaceEmbedding v h) * star (ψ y.out⁻¹) ∂μ) → ∀ y y', L2e fun h => B ((π.loc v).π h y) y') ∧
    ((Cpt fun h => ∫ y, ψ (y.out⁻¹ * finitePlaceEmbedding v h) * star (ψ y.out⁻¹) ∂μ) → ∀ y y', Cpt fun h => B ((π.loc v).π h y) y')
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
namespace FiniteInfinitePlaceEmbedding
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {ψ : G K n → ℂ}

theorem blockScalarDiagonal_eq_scalar (z : (Ad K)ˣ) : blockScalarDiagonal n z = GeneralLinearGroup.scalar (Fin n) z := Units.ext (by
  show diagonal (fun a : Fin n => if a.val < n then (z : Ad K) else 1) = Matrix.scalar (Fin n) z.1
  rw [Matrix.scalar_apply]
  congr 1
  funext a
  simp [a.2])

theorem blockScalarDiagonal_mul_adelic (z w : (Ad K)ˣ) : (blockScalarDiagonal n (z * w) : G K n) = blockScalarDiagonal n z * blockScalarDiagonal n w := by
  simp only [blockScalarDiagonal_eq_scalar, map_mul]

theorem blockScalarDiagonal_one_adelic : (blockScalarDiagonal n (1 : (Ad K)ˣ) : G K n) = 1 := by
  simp only [blockScalarDiagonal_eq_scalar, map_one]

theorem cen_le (h : IsCuspForm ψ) (z : (Ad K)ˣ) (c : ℂ) (hc : ∀ g, ψ (blockScalarDiagonal n z * g) = c * ψ g) : ‖c‖ ≤ 1 := by
  by_contra hlt
  have hlt : 1 < ‖c‖ := not_le.1 hlt
  obtain ⟨a, ha⟩ : ∃ a, ψ a ≠ 0 := by
    by_contra hn
    exact h.ne (funext fun a => not_not.1 (fun e => hn ⟨a, e⟩))
  obtain ⟨C, hC⟩ := h.bdd
  have hp : ∀ m : ℕ, ψ (blockScalarDiagonal n (z ^ m) * a) = c ^ m * ψ a := fun m => by
    induction m with
    | zero => simp [blockScalarDiagonal_one_adelic]
    | succ m ih =>
      rw [pow_succ', blockScalarDiagonal_mul_adelic, mul_assoc, hc, ih, pow_succ']
      ring
  have hpos : 0 < ‖ψ a‖ := norm_pos_iff.2 ha
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C / ‖ψ a‖) hlt
  have := hC (blockScalarDiagonal n (z ^ m) * a)
  rw [hp, norm_mul, norm_pow] at this
  exact absurd ((div_lt_iff₀ hpos).1 hm) (not_lt.2 this)

theorem cen_norm (h : IsCuspForm ψ) (z : (Ad K)ˣ) (c : ℂ) (hc : ∀ g, ψ (blockScalarDiagonal n z * g) = c * ψ g) : ‖c‖ = 1 := by
  obtain ⟨c', hc'⟩ := h.cen z⁻¹
  obtain ⟨a, ha⟩ : ∃ a, ψ a ≠ 0 := by
    by_contra hn
    exact h.ne (funext fun a => not_not.1 (fun e => hn ⟨a, e⟩))
  have e : c' * c = 1 := by
    have e1 : ψ a = c' * c * ψ a := by
      have := hc' (blockScalarDiagonal n z * a)
      rw [← mul_assoc, ← blockScalarDiagonal_mul_adelic, inv_mul_cancel, blockScalarDiagonal_one_adelic, one_mul, hc] at this
      rw [mul_assoc]; exact this
    exact mul_right_cancel₀ ha (by rw [← e1, one_mul])
  have h1 := cen_le h z c hc
  have h2 := cen_le h _ c' hc'
  have e2 : ‖c'‖ * ‖c‖ = 1 := by rw [← norm_mul, e, norm_one]
  nlinarith [norm_nonneg c, norm_nonneg c']

end FiniteInfinitePlaceEmbedding
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace RamanujanSelberg
namespace FiniteInfinitePlaceEmbedding
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {ψ : G K n → ℂ}

def AdeleEqAtPlace (w : CuspidalFunctoriality.Place K) (a b : Ad K) : Prop := match w with
  | .inl v => CuspidalFunctoriality.prI v a = CuspidalFunctoriality.prI v b
  | .inr v => CuspidalFunctoriality.prF v a = CuspidalFunctoriality.prF v b

variable {k : Type} [Field k] [TopologicalSpace k] {p : CuspidalFunctoriality.Place K} {j : GL (Fin n) k →* G K n} {ρ : Ad K →+* k}

structure Dat (p : CuspidalFunctoriality.Place K) (j : GL (Fin n) k →* G K n) (ρ : Ad K →+* k) : Prop where
  jc : Continuous j
  ρc : Continuous ρ
  left : ∀ h, GeneralLinearGroup.map ρ (j h) = h
  mem : ∀ h, j h ∈ CuspidalFunctoriality.LocalGLInAdelic n p
  sep : ∀ a b, ρ a = ρ b → AdeleEqAtPlace p a b

end FiniteInfinitePlaceEmbedding
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open CharactersWithLocalConditions (Fld)
def CuspFormExistsEveryRank : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 0 < n → ∃ f : Form F, f.n = n ∧
  (∀ᶠ v in cofinite, ∃ a, Sat v f.φ a) ∧ ∀ τ, ∃ l, HasInfinitesimalCharacter τ f.φ l
def IsVectorOf₂ {K : Type} [Field K] [NumberField K] (f : Form K) (π : UC K) : Prop := f.n = π.1.1 ∧ ∀ᶠ v in cofinite, Sat v f.φ (sat π v)
end RamanujanSelberg
end
end
section
open Topology Filter
open scoped ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RamanujanSelberg.GlobalConverseIntegrability
open AutomorphicComparison (Rp)
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
def VectorStabilizer₇ (σ : Rp H) (x : σ.Y) : Subgroup H where
  carrier := {h | σ.π h x = x}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq] at *
    rw [map_mul, Module.End.mul_apply, hb, ha]
  one_mem' := by simp
  inv_mem' := fun {a} ha => by
    simp only [Set.mem_setOf_eq] at *
    conv_lhs => rw [← ha]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
theorem mm (σ : Rp H) (a b : H) (x : σ.Y) : σ.π a (σ.π b x) = σ.π (a * b) x := by
  rw [map_mul, Module.End.mul_apply]
def Cyc (σ : Rp H) (w : σ.Y) : Prop := Submodule.span ℂ (Set.range fun g => σ.π g w) = ⊤
theorem Cyc.le {σ : Rp H} {w : σ.Y} (c : Cyc σ w) (U : Submodule ℂ σ.Y) (h : ∀ g, σ.π g w ∈ U) (x : σ.Y) : x ∈ U := by
  have : ⊤ ≤ U := c ▸ Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact h g)
  exact this trivial
theorem smooth {σ : Rp H} {w : σ.Y} (c : Cyc σ w) (o : IsOpen {h | σ.π h w = w}) : SymplecticTransfer.Smooth σ.π := fun x => by
  let U : Submodule ℂ σ.Y :=
    { carrier := {x | (VectorStabilizer₇ σ x : Set H) ∈ 𝓝 1}
      add_mem' := fun {a b} ha hb => mem_of_superset (inter_mem ha hb) fun h hh => by
        show σ.π h (a + b) = a + b
        rw [map_add, show σ.π h a = a from hh.1, show σ.π h b = b from hh.2]
      zero_mem' := mem_of_superset univ_mem fun h _ => map_zero _
      smul_mem' := fun c a ha => mem_of_superset ha fun h hh => by
        show σ.π h (c • a) = c • a
        rw [map_smul, show σ.π h a = a from hh] }
  refine (VectorStabilizer₇ σ x).isOpen_of_mem_nhds (c.le U (fun g => ?_) x)
  have : IsOpen {h : H | σ.π (g⁻¹ * h * g) w = w} := o.preimage (f := fun h => g⁻¹ * h * g) (by fun_prop)
  refine mem_of_superset (this.mem_nhds (by simp)) fun h hh => ?_
  show σ.π h (σ.π g w) = σ.π g w
  conv_rhs => rw [← show σ.π (g⁻¹ * h * g) w = w from hh]
  rw [mm, mm, ← mul_assoc, mul_inv_cancel_left]
theorem admis {σ ρ : Rp H} {w : σ.Y} (c : Cyc σ w) (o : IsOpen {h | σ.π h w = w}) (ha : SymplecticTransfer.Admis ρ.π)
    (hl : ∀ x, x ≠ 0 → ∃ l : σ.Y →ₗ[ℂ] ρ.Y, (∀ g y, l (σ.π g y) = ρ.π g (l y)) ∧ l x ≠ 0) : SymplecticTransfer.Admis σ.π := by
  refine ⟨smooth c o, fun J hJ => ?_⟩
  let M : Submodule ℂ (σ.Y →ₗ[ℂ] ρ.Y) :=
    { carrier := {l | ∀ g y, l (σ.π g y) = ρ.π g (l y)}
      add_mem' := fun {a b} ha hb g y => by simp [ha g y, hb g y]
      zero_mem' := fun g y => by simp
      smul_mem' := fun c a ha g y => by simp [ha g y] }
  obtain ⟨W0, f0, h0⟩ := ha.2 (VectorStabilizer₇ σ w) o
  obtain ⟨W1, f1, h1⟩ := ha.2 J hJ
  have : FiniteDimensional ℂ M := by
    refine FiniteDimensional.of_injective (((LinearMap.applyₗ w).domRestrict M).codRestrict W0 fun l =>
      h0 _ fun k hk => ?_) ((injective_iff_map_eq_zero _).2 fun l e => ?_)
    · show ρ.π k (l.1 w) = l.1 w
      rw [← l.2, show σ.π k w = w from hk]
    · have e' : l.1 w = 0 := congrArg Subtype.val e
      refine Subtype.ext (LinearMap.ext fun x => c.le (LinearMap.ker l.1) (fun g => ?_) x)
      rw [LinearMap.mem_ker, l.2, e', map_zero]
  let b := Module.finBasis ℂ M
  let X : Submodule ℂ σ.Y := ⨅ i, W1.comap (b i).1
  refine ⟨X, FiniteDimensional.of_injective (LinearMap.pi fun i => ((b i).1.domRestrict X).codRestrict W1 fun x =>
    (Submodule.mem_iInf _).1 x.2 i) ((injective_iff_map_eq_zero _).2 fun x e => ?_), fun x hx =>
    (Submodule.mem_iInf _).2 fun i => h1 _ fun k hk => by rw [← (b i).2, hx k hk]⟩
  by_contra hne
  obtain ⟨l, hl1, hl2⟩ := hl x.1 fun h => hne (Subtype.ext h)
  have : (LinearMap.applyₗ x.1).domRestrict M = 0 := b.ext fun i => congrArg Subtype.val (congrFun e i)
  exact hl2 congr($this ⟨l, hl1⟩)
theorem pos' {σ : Rp H} {B} (u : IsInvariantInnerProduct₂ σ B) (a : σ.Y) (h : B a a = 0) : a = 0 := by
  by_contra hne
  have := u.2.2 a hne
  simp [h] at this
theorem mv {σ : Rp H} {B} (u : IsInvariantInnerProduct₂ σ B) (g : H) (a b : σ.Y) : B a (σ.π g b) = B (σ.π g⁻¹ a) b := by
  rw [← u.1 g (σ.π g⁻¹ a), mm, mul_inv_cancel, map_one, Module.End.one_apply]
theorem proj {σ : Rp H} {B} (u : IsInvariantInnerProduct₂ σ B) (hs : SymplecticTransfer.Smooth σ.π) {J : Subgroup H} (hJ : IsCompact (J : Set H))
    (W X : Submodule ℂ σ.Y) (hW : ∀ k ∈ J, ∀ x ∈ W, σ.π k x ∈ W) [FiniteDimensional ℂ X]
    (hX : ∀ x ∈ W, (∀ k ∈ J, σ.π k x = x) → x ∈ X) (b : σ.Y) (hb : ∀ k ∈ J, σ.π k b = b) :
    ∃ b' ∈ W, ∀ x ∈ W, B x b' = B x b := by
  let F : Submodule ℂ σ.Y :=
    { carrier := {x | x ∈ W ∧ ∀ k ∈ J, σ.π k x = x}
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, fun k hk => by rw [map_add, ha.2 k hk, hb.2 k hk]⟩
      zero_mem' := ⟨zero_mem _, fun k _ => map_zero _⟩
      smul_mem' := fun c x hx => ⟨W.smul_mem c hx.1, fun k hk => by rw [map_smul, hx.2 k hk]⟩ }
  have : FiniteDimensional ℂ F := Submodule.finiteDimensional_of_le (show F ≤ X from fun x hx => hX x hx.1 hx.2)
  obtain ⟨y, hy, hyl⟩ := GT.InvariantFormRiesz.riesz (W := F) B (fun a h e => h (pos' u a e)) (B b)
  refine ⟨y, hy.1, fun x hx => ?_⟩
  let τ : Representation ℂ J W := Representation.subrepresentation (σ.π.comp J.subtype) W fun k x hx => hW k k.2 x hx
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJ
  have := GT.InvariantFormRiesz.avg (ρ := τ) (J := ⊤) (fun z => ?_) isCompact_univ ((B y - B b).comp W.subtype)
    (fun k _ z => ?_) (fun z hz => ?_) ⟨x, hx⟩
  · rw [u.2.1 x y, u.2.1 x b]
    exact congrArg conj (sub_eq_zero.1 this)
  · have := (hs z.1).preimage (continuous_subtype_val (p := fun k => k ∈ J))
    convert this using 1
    ext k; exact Subtype.ext_iff
  · show B y (σ.π k z) - B b (σ.π k z) = B y z - B b z
    rw [mv u, mv u, hy.2 _ (inv_mem k.2), hb _ (inv_mem k.2)]
  · show B y z - B b z = 0
    rw [hyl z ⟨z.2, fun k hk => congrArg Subtype.val (hz ⟨k, hk⟩ trivial)⟩, sub_self]
structure Nice (S : Subgroup H) (P : (H → ℂ) → Prop) : Prop where
  zero : P fun _ => 0
  add : ∀ f f', P f → P f' → P fun h => f h + f' h
  smul : ∀ c f, P f → P fun h => c * f h
  cg : ∀ f f', (∀ h ∈ S, f h = f' h) → P f → P f'
  left : ∀ s ∈ S, ∀ f, P f → P fun h => f (s * h)
  conjugation₂ : ∀ g f, P f → P fun h => f (g⁻¹ * h * g)
variable {S : Subgroup H}
theorem matrixCoefficient_property_of_cyclic (hS : IsClosed (S : Set H)) (hK : ∀ U ∈ 𝓝 (1 : H), ∃ J : Subgroup H, IsOpen (J : Set H) ∧ IsCompact (J : Set H) ∧ (J : Set H) ⊆ U)
    (hZ : ∀ J : Subgroup H, IsOpen (J : Set H) → {g | ∃ z ∈ J, z ∈ Subgroup.center H ∧ z⁻¹ * g ∈ J ⊓ S} ∈ 𝓝 (1 : H))
    {σ : Rp H} {B} (u : IsInvariantInnerProduct₂ σ B) (ha : SymplecticTransfer.Admis σ.π) {w : σ.Y} (c : Cyc σ w) {P} (N : Nice S P)
    (h : P fun h => B (σ.π h w) w) (a b : σ.Y) : P fun h => B (σ.π h a) b := by
  have key : ∀ b, P fun h => B (σ.π h w) b := fun b => by
    obtain ⟨J, Jo, Jc, hJ⟩ := hK _ (((ha.1 w).inter (ha.1 b)).mem_nhds (by simp))
    let W := Submodule.span ℂ (Set.range fun s : S => σ.π s w)
    have hW : ∀ k ∈ S, ∀ x ∈ W, σ.π k x ∈ W := fun k hk x hx =>
      (show W ≤ W.comap (σ.π k) from Submodule.span_le.2 (by
        rintro _ ⟨s, rfl⟩; exact Submodule.subset_span ⟨⟨k, hk⟩ * s, (mm ..).symm⟩)) hx
    let J' : Subgroup H := Subgroup.closure {g | ∃ z ∈ J, z ∈ Subgroup.center H ∧ z⁻¹ * g ∈ J ⊓ S}
    obtain ⟨X, fX, hX⟩ := ha.2 J' (J'.isOpen_of_mem_nhds (mem_of_superset (hZ J Jo) Subgroup.subset_closure))
    have hx' : ∀ x : σ.Y, (∀ k ∈ J ⊓ S, σ.π k x = x) → x ∈ X := fun x fx => hX x fun k hk => by
      refine (show J' ≤ VectorStabilizer₇ σ x from (Subgroup.closure_le _).2 ?_) hk
      rintro g ⟨z, hz, zc, hg⟩
      have t : ∀ y, σ.π z y = y := c.le (LinearMap.eqLocus (σ.π z) LinearMap.id) fun g => by
        show σ.π z (σ.π g w) = σ.π g w
        rw [mm, ← Subgroup.mem_center_iff.1 zc, ← mm, show σ.π z w = w from (hJ hz).1]
      show σ.π g x = x
      rw [← mul_inv_cancel_left z g, ← mm, fx _ hg, t]
    obtain ⟨b', hb', e⟩ := proj u ha.1 (J := J ⊓ S) (Jc.inter_right hS) W X (fun k hk => hW k hk.2)
      (fun x _ => hx' x) b fun k hk => (hJ hk.1).2
    · refine N.cg _ _ (fun h hh => e _ (Submodule.subset_span ⟨⟨h, hh⟩, rfl⟩)) ?_
      clear e
      induction hb' using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨s, rfl⟩ := hx
        simpa only [mv u, mm] using N.left _ (inv_mem s.2) _ h
      | zero => simpa using N.zero
      | add x y _ _ hx hy => simpa using N.add _ _ hx hy
      | smul t x _ hx => simpa using N.smul (conj t) _ hx
  let U : Submodule ℂ σ.Y :=
    { carrier := {a | P fun h => B (σ.π h a) b}
      add_mem' := fun {x y} hx hy => by simpa using N.add _ _ hx hy
      zero_mem' := by simpa using N.zero
      smul_mem' := fun t x hx => by simpa using N.smul t _ hx }
  refine c.le U (fun g => ?_) a
  show P fun h => B (σ.π h (σ.π g w)) b
  have := N.conjugation₂ g _ (key (σ.π g⁻¹ b))
  simpa only [mv u, mm, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul] using this
theorem emb (hK : ∀ U ∈ 𝓝 (1 : H), ∃ J : Subgroup H, IsOpen (J : Set H) ∧ IsCompact (J : Set H) ∧ (J : Set H) ⊆ U)
    {σ ρ : Rp H} {B} (u : IsInvariantInnerProduct₂ σ B) (ha : SymplecticTransfer.Admis σ.π) (hg : ρ.Good) (l : σ.Y →ₗ[ℂ] ρ.Y)
    (hl : ∀ g y, l (σ.π g y) = ρ.π g (l y)) {w : σ.Y} (h0 : l w ≠ 0) :
    ∃ j : ρ.Y →ₗ[ℂ] σ.Y, (∀ g y, j (ρ.π g y) = σ.π g (j y)) ∧ ∀ y, l (j y) = y := by
  obtain ⟨J, Jo, Jc, hJ⟩ := hK _ ((ha.1 w).mem_nhds (by simp))
  obtain ⟨X, fX, hX⟩ := ha.2 J Jo
  have ki : ∀ k, ∀ x ∈ LinearMap.ker l, σ.π k x ∈ LinearMap.ker l := fun k x hx => by
    rw [LinearMap.mem_ker] at hx ⊢; rw [hl, hx, map_zero]
  obtain ⟨b, hb, e⟩ := proj u ha.1 Jc (LinearMap.ker l) X (fun k _ => ki k) (fun x _ => hX x) w fun k hk => hJ hk
  let O : Submodule ℂ σ.Y := ⨅ x : LinearMap.ker l, LinearMap.ker (B.flip x.1)
  have mO : ∀ y, y ∈ O ↔ ∀ x ∈ LinearMap.ker l, B y x = 0 := fun y => by simp [O]
  have Oi : ∀ g, ∀ y ∈ O, σ.π g y ∈ O := fun g y hy => (mO _).2 fun x hx => by
    have := mv u g⁻¹ y x
    rw [inv_inv] at this
    rw [← this]; exact (mO _).1 hy _ (ki _ _ hx)
  have inj : ∀ y ∈ O, l y = 0 → y = 0 := fun y hy h => pos' u y ((mO _).1 hy y h)
  have sur : O.map l = ⊤ := by
    refine (hg.2.2 _ ?_).resolve_left fun h => h0 ?_
    · rintro g _ ⟨y, hy, rfl⟩
      exact ⟨_, Oi g y hy, hl g y⟩
    · have : l (w - b) ∈ O.map l := ⟨_, (mO _).2 fun x hx => by rw [u.2.1, map_sub, e x hx]; simp, rfl⟩
      rw [h, map_sub, show l b = 0 from hb, sub_zero] at this
      exact this
  let E := LinearEquiv.ofBijective (l.domRestrict O)
    ⟨(injective_iff_map_eq_zero _).2 fun y h => Subtype.ext (inj y y.2 h), fun y => by
      obtain ⟨x, hx, rfl⟩ : y ∈ O.map l := sur ▸ trivial
      exact ⟨⟨x, hx⟩, rfl⟩⟩
  have r : ∀ y, l (E.symm y).1 = y := fun y => E.apply_symm_apply y
  refine ⟨O.subtype.comp E.symm.toLinearMap, fun g y => sub_eq_zero.1 (inj _ (sub_mem (E.symm _).2 (Oi g _ (E.symm _).2)) ?_), r⟩
  show l ((E.symm _).1 - σ.π g (E.symm y).1) = 0
  rw [map_sub, hl, r, r, sub_self]
theorem main (hS : IsClosed (S : Set H)) (hK : ∀ U ∈ 𝓝 (1 : H), ∃ J : Subgroup H, IsOpen (J : Set H) ∧ IsCompact (J : Set H) ∧ (J : Set H) ⊆ U)
    (hZ : ∀ J : Subgroup H, IsOpen (J : Set H) → {g | ∃ z ∈ J, z ∈ Subgroup.center H ∧ z⁻¹ * g ∈ J ⊓ S} ∈ 𝓝 (1 : H))
    {σ ρ : Rp H} {B} (u : IsInvariantInnerProduct₂ σ B) {w : σ.Y} (w0 : w ≠ 0) (c : Cyc σ w) (o : IsOpen {h | σ.π h w = w}) (hg : ρ.Good) (ha : SymplecticTransfer.Admis ρ.π)
    (hl : ∀ x, x ≠ 0 → ∃ l : σ.Y →ₗ[ℂ] ρ.Y, (∀ g y, l (σ.π g y) = ρ.π g (l y)) ∧ l x ≠ 0) :
    ∃ B', IsInvariantInnerProduct₂ ρ B' ∧ ∀ P, Nice S P → (P fun h => B (σ.π h w) w) → ∀ y y', P fun h => B' (ρ.π h y) y' := by
  have hσ := admis c o ha hl
  obtain ⟨l, l1, l2⟩ := hl w w0
  obtain ⟨j, j1, j2⟩ := emb hK u hσ hg l l1 l2
  let B' : ρ.Y →ₗ[ℂ] ρ.Y →ₗ⋆[ℂ] ℂ := ((B.comp j).flip.comp j).flip
  have hB : ∀ a b, B' a b = B (j a) (j b) := fun _ _ => rfl
  refine ⟨B', ⟨fun g a b => by rw [hB, hB, j1, j1, u.1], fun a b => u.2.1 _ _, fun a a0 => u.2.2 _ fun h => a0 ?_⟩,
    fun P N h y y' => ?_⟩
  · rw [← j2 a, h, map_zero]
  · simpa only [hB, j1] using matrixCoefficient_property_of_cyclic hS hK hZ u hσ c N h (j y) (j y')
end RamanujanSelberg.GlobalConverseIntegrability
end
end
