import Functoriality.SmallRank.PadicGroups.IntertwiningOperators.LiftedRadicals
import Functoriality.SmallRank.PadicGroups.IntertwiningOperators.UnipotentModulus
import Functoriality.SmallRank.PadicGroups.MetaplecticCover.SiegelCharacter
import Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.GeneralLinearBounds
import Functoriality.SmallRank.LFunctions.LocalFactors.ConeSum
import Functoriality.SmallRank.PadicGroups.MetaplecticCover.SignedPermutations
import Functoriality.SmallRank.PadicGroups.MetaplecticCover.ParabolicSubgroups
import Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.UnramifiedComputation
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.PolynomialSectionFamilies
open AdelicSymplecticBasics LocalFactorsTheory
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 : Fam n v} {l l' l'' : 𝔣.Ch}
theorem mem_GSp {z f} : f ∈ GSp M 𝔣 l z ↔ IsGenuineInducedSection M 𝔣 l z f := by
  let S : Submodule ℂ (M.G → 𝔣.Y) :=
    { carrier := {f | IsGenuineInducedSection M 𝔣 l z f}
      zero_mem' := ⟨by simp, by simp, by simp, by simp⟩
      add_mem' := fun h h' => ⟨fun x => by simp [h.1 x, h'.1 x, add_comm], fun b p x a c => by
          simp only [Pi.add_apply, h.2.1 b p x a c, h'.2.1 b p x a c, map_add, smul_add],
        fun u hu x => by simp [h.2.2.1 u hu, h'.2.2.1 u hu], M.open_add h.2.2.2 h'.2.2.2⟩
      smul_mem' := fun c f h => ⟨fun x => by simp [h.1 x], fun b p x a c' => by
          simp only [Pi.smul_apply, h.2.1 b p x a c', map_smul, smul_comm c],
        fun u hu x => by simp [h.2.2.1 u hu], M.open_smul h.2.2.2 c⟩ }
  exact SetLike.ext_iff.1 S.span_eq f
variable (M 𝔣) in
def IsPolynomialFamily (l : 𝔣.Ch) (g : 𝔣.Z → M.G → 𝔣.Y) : Prop := ∃ (m : ℕ) (ρ : Fin m → 𝔣.Z → ℂ)
  (f' : Fin m → 𝔣.Z → M.G → 𝔣.Y), (∀ j, Laurent (qv v) (ρ j) ∧ IsFlatGenuineSection M 𝔣 l (f' j)) ∧ ∀ z, g z = ∑ j, ρ j z • f' j z
theorem IsPolynomialFamily.mk' {ι : Type} [Fintype ι] {g} (ρ : ι → 𝔣.Z → ℂ) (f' : ι → 𝔣.Z → M.G → 𝔣.Y)
    (h : ∀ j, Laurent (qv v) (ρ j) ∧ IsFlatGenuineSection M 𝔣 l (f' j)) (e : ∀ z, g z = ∑ j, ρ j z • f' j z) : IsPolynomialFamily M 𝔣 l g :=
  ⟨_, ρ ∘ (Fintype.equivFin ι).symm, f' ∘ (Fintype.equivFin ι).symm, fun j => h _, fun z =>
    (e z).trans ((Fintype.equivFin ι).symm.sum_comp fun j => ρ j z • f' j z).symm⟩
theorem IsPolynomialFamily.of {f} (h : IsFlatGenuineSection M 𝔣 l f) : IsPolynomialFamily M 𝔣 l f :=
  ⟨1, fun _ _ => 1, fun _ => f, fun _ => ⟨.const 1, h⟩, by simp⟩
theorem IsPolynomialFamily.sec {g} (h : IsPolynomialFamily M 𝔣 l g) (z) : IsGenuineInducedSection M 𝔣 l z (g z) := by
  obtain ⟨m, ρ, f, a, e⟩ := h
  rw [e, ← mem_GSp]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (mem_GSp.2 ((a j).2.1 z))
theorem IsPolynomialFamily.laurent_coefficient_of_polynomialFamily (hl : 𝔣.Reg l) {g} (h : IsPolynomialFamily M 𝔣 l g) (x y) : Laurent (qv v) fun z => 𝔣.cof y (g z x) := by
  obtain ⟨m, ρ, f, a, e⟩ := h
  simp only [e, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, smul_eq_mul]
  refine LC.lsum _ fun j _ => (a j).1.mul ?_
  have := (G4.ht_laurent hl (M.pr x) 0).mul (.const (𝔣.cof y (f j 0 x)))
  convert this using 2 with z
  rw [G4.flat_eq hl (a j).2 z 0 x, map_smul, smul_eq_mul]
variable (M 𝔣) in
def Op (l l' : 𝔣.Ch) (A : 𝔣.Z → (M.G → 𝔣.Y) →ₗ[ℂ] (M.G → 𝔣.Y)) : Prop :=
  (∀ z f, IsGenuineInducedSection M 𝔣 l z f → IsGenuineInducedSection M 𝔣 l' z (A z f) ∧ ∀ x, A z (rt x f) = rt x (A z f)) ∧
  ∀ f, IsFlatGenuineSection M 𝔣 l f → IsPolynomialFamily M 𝔣 l' fun z => A z (f z)
theorem Op.of {D A} (h : IsRationalIntertwiner M 𝔣 l l' D A) : Op M 𝔣 l l' A := ⟨h.2.2.1, h.2.2.2.1⟩
theorem Op.pf {A} (h : Op M 𝔣 l l' A) {g} (hg : IsPolynomialFamily M 𝔣 l g) : IsPolynomialFamily M 𝔣 l' fun z => A z (g z) := by
  obtain ⟨m, ρ, f, a, e⟩ := hg
  choose k ρ' f' b e' using fun j => h.2 _ (a j).2
  refine IsPolynomialFamily.mk' (ι := Σ j, Fin (k j)) (fun p z => ρ p.1 z * ρ' p.1 p.2 z) (fun p => f' p.1 p.2)
    (fun p => ⟨(a _).1.mul (b _ _).1, (b _ _).2⟩) fun z => ?_
  simp only [e, map_sum, map_smul, Fintype.sum_sigma, mul_smul, ← Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => congrArg _ (e' j z)
theorem Op.id : Op M 𝔣 l l fun _ => LinearMap.id := ⟨fun _ _ h => ⟨h, fun _ => rfl⟩, fun _ h => .of h⟩
theorem Op.comp {A B} (h : Op M 𝔣 l l' A) (h' : Op M 𝔣 l' l'' B) : Op M 𝔣 l l'' fun z => B z ∘ₗ A z :=
  ⟨fun z f a => ⟨(h'.1 z _ (h.1 z f a).1).1, fun x => by
    simp only [LinearMap.comp_apply, (h.1 z f a).2, (h'.1 z _ (h.1 z f a).1).2]⟩,
    fun f a => h'.pf (h.2 f a)⟩
theorem ext_flat (hl : 𝔣.Reg l) {z f} (h : IsGenuineInducedSection M 𝔣 l z f) : ∃ g, IsFlatGenuineSection M 𝔣 l g ∧ g z = f :=
  ⟨_, G4.flat_tw hl h, funext fun x => by simp [G4.ht, G4.blockCharacter_zero]⟩
theorem flat_ne (hl : 𝔣.Reg l) {f} (h : IsFlatGenuineSection M 𝔣 l f) {z} (h0 : f z ≠ 0) :
    ∃ x y c, c ≠ 0 ∧ M.pr x ∈ Kv n v ∧ ∀ z, 𝔣.cof y (f z x) = c := by
  by_contra hc
  push Not at hc
  refine h0 (G4.gluedSection_ext hl (h.1 z) (mem_GSp.1 (zero_mem _)) fun x hx => G1.cof_sep 𝔣 _ fun y => ?_)
  by_contra e
  obtain ⟨z', h'⟩ := hc x y _ e hx
  exact h' (by rw [h.2 z' z x hx])
theorem Op.ext (hl : 𝔣.Reg l) (hl' : 𝔣.Reg l') {A B} (hA : Op M 𝔣 l l' A) (hB : Op M 𝔣 l l' B) {a b}
    (ha : Laurent (qv v) a) (hb : Laurent (qv v) b) {U : Set 𝔣.Z} (hU : IsOpen U) (hn : U.Nonempty)
    (e : ∀ z ∈ U, ∀ f, IsGenuineInducedSection M 𝔣 l z f → a z • A z f = b z • B z f) (z f) (hf : IsGenuineInducedSection M 𝔣 l z f) :
    a z • A z f = b z • B z f := by
  obtain ⟨g, hg, rfl⟩ := ext_flat hl hf
  refine funext fun x => sub_eq_zero.1 (G1.cof_sep 𝔣 _ fun y => ?_)
  have := LocalZetaIntegrals.laurent_eq_of_eqOn_open (one_lt_residueCard₇ v) (ha.mul ((hA.2 g hg).laurent_coefficient_of_polynomialFamily hl' x y)) (hb.mul ((hB.2 g hg).laurent_coefficient_of_polynomialFamily hl' x y)) hU hn
    (fun z hz => by simpa using congrArg (fun w => 𝔣.cof y (w x)) (e z hz _ (hg.1 z))) z
  simpa [sub_eq_zero] using this
theorem Op.scalar (hl : 𝔣.Reg l) (hI : StIrrG M 𝔣) {A} (hA : Op M 𝔣 l l A) : ∃ a, Laurent (qv v) a ∧
    (∀ z f, IsGenuineInducedSection M 𝔣 l z f → A z f = a z • f) ∧ ((∀ z f, IsGenuineInducedSection M 𝔣 l z f → f = 0) → a = fun _ => 1) := by
  by_cases h : ∀ z f, IsGenuineInducedSection M 𝔣 l z f → f = 0
  · exact ⟨_, .const 1, fun z f hf => by simp [h z f hf], fun _ => rfl⟩
  push Not at h
  obtain ⟨z₀, f₀, h0, h1⟩ := h
  obtain ⟨g, hg, rfl⟩ := ext_flat hl h0
  obtain ⟨x, y, c, hc, -, e⟩ := flat_ne hl hg h1
  obtain ⟨G, hG, G0, H⟩ := hI l hl
  have la := ((hA.2 g hg).laurent_coefficient_of_polynomialFamily hl x y).mul (.const c⁻¹)
  refine ⟨_, la, fun z f hf => ?_, fun h => (h1 (h _ _ h0)).elim⟩
  have := Op.ext hl hl hA Op.id (.const 1) la (U := {z | G z ≠ 0})
    (isOpen_ne_fun (hG.cont (one_lt_residueCard₇ v)) continuous_const) (Function.ne_iff.1 G0) (fun z hz f hf => by
      obtain ⟨c', h'⟩ := (H z hz).1 (A z) (hA.1 z)
      simp [h' _ hf, h' _ (hg.1 z), e, hc]) z f hf
  simpa using this
theorem Op.gen (hl : 𝔣.Reg l) (hl' : 𝔣.Reg l') {A} (hA : Op M 𝔣 l l' A) {z₀ f} (hf : IsGenuineInducedSection M 𝔣 l z₀ f)
    (h0 : A z₀ f ≠ 0) : ∃ G, Laurent (qv v) G ∧ G ≠ 0 ∧ ∀ z, G z ≠ 0 → ∃ f, IsGenuineInducedSection M 𝔣 l z f ∧ A z f ≠ 0 := by
  obtain ⟨g, hg, rfl⟩ := ext_flat hl hf
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  obtain ⟨y, hy⟩ := not_forall.1 (mt (G1.cof_sep 𝔣 _) hx)
  exact ⟨_, (hA.2 g hg).laurent_coefficient_of_polynomialFamily hl' x y, fun e => hy (congrFun e z₀), fun z hz =>
    ⟨g z, hg.1 z, fun e => hz (by simp [e])⟩⟩
end SymplecticTransfer.PolynomialSectionFamilies
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace SymplecticTransfer.PolynomialSectionFamilies.K
open AdelicSymplecticBasics G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}

section mat
variable {A : Type} [CommRing A] (α β : Fin n)
def SymmetricElementaryMatrix : Matrix (Fin n) (Fin n) A := of fun a b => if (a = α ∧ b = β) ∨ (a = β ∧ b = α) then 1 else 0
def PP : Matrix (Fin n) (Fin n) A := diagonal fun a => if a = α ∨ a = β then 1 else 0
theorem transpose_EE : (SymmetricElementaryMatrix α β : Matrix _ _ A)ᵀ = SymmetricElementaryMatrix α β := by
  ext a b; simp only [SymmetricElementaryMatrix, transpose_apply, of_apply]; congr 1; exact propext (by tauto)
def bE (t : A) : Sym n A := ⟨t • SymmetricElementaryMatrix α β, by
  change (t • SymmetricElementaryMatrix α β)ᵀ = _; rw [transpose_smul, transpose_EE]⟩
def uu (t : A) : Sp n A := wSp n A * nS (bE α β t) * (wSp n A)⁻¹
end mat
variable (α β : Fin n)
end SymplecticTransfer.PolynomialSectionFamilies.K
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace SymplecticTransfer.PolynomialSectionFamilies.K
open AdelicSymplecticBasics G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
variable {ψ : AddChar (Fv F v) Circle}
theorem lf (hc : Continuous ψ) (h : OddUnram v ψ) : LocalFactorsTheory.LF (localFieldHaar v) (qv v) ψ :=
  ⟨one_lt_residueCard₇ v, fun b => exists_norm_zpow, fun j => by
      have : Metric.closedBall (0 : Fv F v) (qv v ^ j) = {x | ‖x‖ ≤ qv v ^ j} := by ext; simp
      rw [this, Measure.real, localVolume_ball, ENNReal.toReal_ofReal (zpow_pos (residueCard_pos₃ v) _).le],
    h.1, hc, h.2.1, by
      obtain ⟨b, h1, h2⟩ := h.2.2
      exact ⟨b, h1.antisymm ((one_lt_norm_iff b).1 (not_le.1 fun h' => h2 (h.2.1 b h'))), h2⟩⟩
variable (ψ) in
def GG (α β : Fin n) (t : Fv F v) : ℂ :=
  ∫ x in {x | ‖x‖ ≤ 1}, (ψ ((x ᵥ* (bE α β t).1) ⬝ᵥ x / 2) : ℂ) ∂integralVectorHaar n v
theorem quad (α β : Fin n) (t : Fv F v) (x : Fin n → Fv F v) : (x ᵥ* (bE α β t).1) ⬝ᵥ x / 2 =
    if α = β then t * x α ^ 2 / 2 else t * x α * x β := by
  have e : (SymmetricElementaryMatrix α β : Matrix _ _ (Fv F v)) = if α = β then single α α 1 else single α β 1 + single β α 1 := by
    refine Matrix.ext fun a b => ?_
    split_ifs with h
    · subst h; simp [SymmetricElementaryMatrix, single, eq_comm]
    · simp only [SymmetricElementaryMatrix, single, of_apply, Matrix.add_apply, eq_comm (a := a), eq_comm (a := b)]
      split_ifs <;> simp_all
  have s : ∀ a b : Fin n, (x ᵥ* single a b (1 : Fv F v)) ⬝ᵥ x = x a * x b := fun a b => by
    rw [← dotProduct_mulVec, single_mulVec, one_mul]; exact dotProduct_single _ _ _
  simp only [bE, vecMul_smul, smul_dotProduct, e]
  split_ifs
  · rw [s, smul_eq_mul]; ring
  · rw [vecMul_add, add_dotProduct, s, s]; simp; ring
end SymplecticTransfer.PolynomialSectionFamilies.K
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace SymplecticTransfer.PolynomialSectionFamilies.K
open AdelicSymplecticBasics G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
variable {𝔣 : Fam n v} {i j : Fin 𝔣.β.r} {l l' : 𝔣.Ch}
@[reducible] def uB (hu : Function.Injective 𝔣.β.blk) (k) : Unique (𝔣.β.B k) :=
  ⟨⟨⟨(𝔣.β.surj k).choose, (𝔣.β.surj k).choose_spec⟩⟩, fun a =>
    Subtype.ext (hu (a.2.trans (𝔣.β.surj k).choose_spec.symm))⟩
end SymplecticTransfer.PolynomialSectionFamilies.K
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.PolynomialSectionFamilies
open AdelicSymplecticBasics LocalFactorsTheory
theorem cancel_line {D I R : ℂ → ℂ} (hD : Differentiable ℂ D) (h0 : ∃ s, D s ≠ 0) (hI : ContinuousAt I 0)
    (hR : ContinuousAt R 0) (e : ∀ᶠ s in 𝓝 0, D s * I s = D s * R s) : I 0 = R 0 := by
  have a := hD.differentiableOn.analyticOnNhd isOpen_univ
  rcases (a 0 trivial).eventually_eq_zero_or_eventually_ne_zero with h | h
  · obtain ⟨s, hs⟩ := h0
    exact (hs (a.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial h trivial)).elim
  · refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] 0) (hI.tendsto.mono_left nhdsWithin_le_nhds)
      (hR.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [h, e.filter_mono nhdsWithin_le_nhds] with s a b using mul_left_cancel₀ a b
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 : Fam n v} {l l' l'' : 𝔣.Ch}
end SymplecticTransfer.PolynomialSectionFamilies
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.PolynomialSectionFamilies
open AdelicSymplecticBasics LocalFactorsTheory
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 : Fam n v} {l l' l'' : 𝔣.Ch}
theorem cs_uniq {y} {W W' : GL (Fin n) (Fv F v) → ℂ} (h : IsCasselmanShalika ψ y W) (h' : IsCasselmanShalika ψ y W') : W = W' :=
  funext fun g => by
    obtain ⟨u, μ, k, hk, hu, rfl⟩ := iwasawa_GL g
    rw [h u μ k hk hu, h' u μ k hk hu]
theorem schur_perm (π : Equiv.Perm (Fin n)) (μ) (y : Fin n → ℂ) : schur μ (y ∘ π) = schur μ y := by
  have : ∀ k, hc (y ∘ π) k = hc y k := fun k => by
    simp only [hc, ← MvPolynomial.eval_rename, MvPolynomial.rename_hsymm]
  simp only [schur, this]
  rw [← Equiv.prod_comp π y]; rfl
end SymplecticTransfer.PolynomialSectionFamilies
end
end
