import Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.PeterWeylAveraging
import Functoriality.SmallRank.AutomorphicForms.GenuineSections.CoverSigns
import Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.SymplecticIsomorphism
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FiniteDifferences
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.E5
open AdelicSymplecticBasics AdelicThetaCover E4
section
variable {H H' : Type} [Group H] [Group H']
def FinOn (S : Set H) (f : H → ℂ) : Prop := FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt k f) '' S))
theorem FinOn.of_le {S : Set H} {f : H → ℂ} (V : Submodule ℂ (H → ℂ)) [FiniteDimensional ℂ V]
    (h : ∀ k ∈ S, rt k f ∈ V) : FinOn S f :=
  Submodule.finiteDimensional_of_le (S₂ := V) (Submodule.span_le.2 (by rintro _ ⟨k, hk, rfl⟩; exact h k hk))
theorem FinOn.mul {S : Set H} {f g : H → ℂ} (hf : FinOn S f) (hg : FinOn S g) : FinOn S (f * g) := by
  have a := (Submodule.fg_iff_finiteDimensional _).2 hf
  have b := (Submodule.fg_iff_finiteDimensional _).2 hg
  have := (Submodule.fg_iff_finiteDimensional _).1 (a.mul b)
  exact FinOn.of_le _ fun k hk => Submodule.mul_mem_mul (M := Submodule.span ℂ ((fun k => rt k f) '' S))
    (N := Submodule.span ℂ ((fun k => rt k g) '' S)) (Submodule.subset_span ⟨k, hk, rfl⟩)
    (Submodule.subset_span ⟨k, hk, rfl⟩)
theorem FinOn.comp {S : Set H} {S' : Set H'} (p : H →* H') (h : ∀ k ∈ S, p k ∈ S') {f : H' → ℂ}
    (hf : FinOn S' f) : FinOn S (f ∘ p) := by
  have : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt k f) '' S')) := hf
  refine FinOn.of_le ((Submodule.span ℂ ((fun k => rt k f) '' S')).map (LinearMap.funLeft ℂ ℂ p)) fun k hk =>
    ⟨_, Submodule.subset_span ⟨_, h k hk, rfl⟩, ?_⟩
  ext x; simp [LinearMap.funLeft]
theorem FinOn.rt {S : Set H} {f : H → ℂ} (hf : FinOn S f) {y : H} (h : ∀ k ∈ S, k * y ∈ S) :
    FinOn S (rt y f) := by
  have : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k f) '' S)) := hf
  exact FinOn.of_le (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k f) '' S)) fun k hk => by rw [rightTranslate_rightTranslate]; exact Submodule.subset_span ⟨_, h k hk, rfl⟩
theorem finOn_range {K : Type} {j : K → H} {f : H → ℂ} :
    FinOn (Set.range j) f ↔ FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k => rt (j k) f)) := by
  rw [FinOn, ← Set.range_comp]; rfl
end
section
variable {n : ℕ} {α : ℝ} (N : MpR n α)
instance mprT2 : T2Space N.G := ⟨fun x y h => by
  by_cases e : N.pr x = N.pr y
  · exact N.cov.isSeparatedMap x y e h
  · exact separated_by_continuous N.cov.continuous e⟩
theorem mpr_cpt : IsCompact {y : N.G | N.pr y ∈ Kre n} := by
  have h : ∀ g : Sp n ℝ, ∃ U ∈ 𝓝 g, ∃ A, IsCompact A ∧ ∀ y, N.pr y ∈ U → y ∈ A := fun g => by
    obtain ⟨y, rfl⟩ := N.surj g
    obtain ⟨e, hy, he⟩ := N.cov.isLocalHomeomorph y
    obtain ⟨K, hK, h1, h2⟩ := exists_compact_subset e.open_target (e.map_source hy)
    have hA : IsCompact (e.symm '' K) := hK.image_of_continuousOn (e.continuousOn_symm.mono h2)
    refine ⟨K, he ▸ mem_interior_iff_mem_nhds.1 h1, _, hA.union (hA.image (continuous_const_mul N.zz)),
      fun x hx => ?_⟩
    have : N.pr x = N.pr (e.symm (N.pr x)) := by
      conv_rhs => rw [he]
      exact (e.right_inv (h2 (he ▸ hx))).symm.trans (by rw [he])
    rcases realMetaplectic_eq_or_eq_center_mul N this with a | a
    · exact Or.inl ⟨_, hx, a.symm⟩
    · exact Or.inr ⟨_, ⟨_, hx, rfl⟩, a.symm⟩
  choose U hU A hA hs using h
  obtain ⟨t, -, ht⟩ := (Kre_compact (n := n)).elim_nhds_subcover U fun g _ => hU g
  refine (t.isCompact_biUnion fun g _ => hA g).of_isClosed_subset
    (Kre_compact.isClosed.preimage N.cov.continuous) fun y hy => ?_
  obtain ⟨g, hg, h⟩ := Set.mem_iUnion₂.1 (ht hy)
  exact Set.mem_iUnion₂.2 ⟨g, hg, hs g y h⟩
end
section
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {χ : AddChar (Fv F v) Circle} (N : Mp n v χ)
theorem isOpen_congruenceSubgroup_subgroupOf (m : ℕ) : IsOpen ((Kvc n v m).subgroupOf N.K' : Set N.K') :=
  (Kvc_open m).preimage continuous_subtype_val
theorem exists_congruenceSubgroup_of_eventually {p : N.K' → Prop} (h : ∀ᶠ k in 𝓝 1, p k) : ∃ m, ∀ g ∈ Kvc n v m, ∃ h : g ∈ N.K', p ⟨g, h⟩ := by
  obtain ⟨m, hm⟩ := exists_Kvc (N.K'_open.isOpenEmbedding_subtypeVal.image_mem_nhds.2 h)
  exact ⟨m, fun g hg => by obtain ⟨k, hk, rfl⟩ := hm g hg; exact ⟨k.2, hk⟩⟩
end
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
variable (C) in
def RealCoverCompact : Subgroup (∀ w, (C.re w).G) where
  carrier := {y | ∀ w, (C.re w).pr (y w) ∈ Kre n}
  one_mem' := fun w => by simp
  mul_mem' := fun a b w => by simpa using mul_mem (a w) (b w)
  inv_mem' := fun a w => by simpa using a w
instance compactSpace_coverMaximalCompact : CompactSpace (RealCoverCompact C) := isCompact_iff_compactSpace.1 (by
  have := isCompact_univ_pi fun w => mpr_cpt (C.re w)
  convert this using 1
  ext g; simp only [Set.mem_pi, Set.mem_univ, true_imp_iff]; rfl)
variable (C M) in
def realCoverEmbedding : (∀ w, (C.re w).G) →* AdelicMetaplecticGroup C M := (MonoidHom.inl _ _).comp (MonoidHom.inl _ _)
theorem realCoverEmbedding_eq (y) : realCoverEmbedding C M y = ((y, 1), 1) := rfl
variable (C M) in
def Lev (f : AdelicMetaplecticGroup C M → ℂ) : Prop :=
  ∃ (J0 : ∀ v : S0, Subgroup (C.fin v).K') (J : ∀ v, Subgroup (M v).K'),
    (∀ v, IsOpen (J0 v : Set (C.fin v).K')) ∧ (∀ v, IsOpen (J v : Set (M v).K')) ∧ (∀ᶠ v in cofinite, J v = ⊤) ∧
    ∀ k : AdelicMetaplecticGroup C M, k.1.1 = 1 → (∀ v, ∃ j ∈ J0 v, k.1.2 v = (C.fin v).s j) →
      (∀ v, ∃ j ∈ J v, k.2.1.2 v = (M v).s j) → rt k f = f
theorem Lev.mul {f g : AdelicMetaplecticGroup C M → ℂ} (hf : Lev C M f) (hg : Lev C M g) : Lev C M (f * g) := by
  obtain ⟨a, b, h1, h2, h3, h4⟩ := hf
  obtain ⟨a', b', h1', h2', h3', h4'⟩ := hg
  refine ⟨fun v => a v ⊓ a' v, fun v => b v ⊓ b' v, fun v => (h1 v).inter (h1' v), fun v => (h2 v).inter (h2' v),
    by filter_upwards [h3, h3'] with v e e'; rw [e, e', inf_idem], fun k k1 k2 k3 => ?_⟩
  have e := h4 k k1 (fun v => (k2 v).imp fun _ h => ⟨h.1.1, h.2⟩) fun v => (k3 v).imp fun _ h => ⟨h.1.1, h.2⟩
  have e' := h4' k k1 (fun v => (k2 v).imp fun _ h => ⟨h.1.2, h.2⟩) fun v => (k3 v).imp fun _ h => ⟨h.1.2, h.2⟩
  show rt k f * rt k g = f * g
  rw [e, e']
theorem good_ae : ∀ᶠ v : Pf F S0 in cofinite, OddUnram v.1 (ψ.loc v) := by
  filter_upwards [ψ.unram, eventually_norm_finiteAdeleEval_unit_eq_one (Units.map (toFiniteAdelesAway F S0).toMonoidHom (Units.mk0 (2 : F) two_ne_zero))] with v a b
  exact ⟨by simpa [map_ofNat] using b, a⟩
theorem Lev.rt {f : AdelicMetaplecticGroup C M → ℂ} (hf : Lev C M f) (y : C.G) : Lev C M (rt (y, 1) f) := by
  obtain ⟨a, b, h1, h2, h3, h4⟩ := hf
  have := fun v => exists_congruenceSubgroup_of_eventually (C.fin v) (LA.ev_conj (C.fin v) (y.2 v)⁻¹ (p := (· ∈ a v)) ((h1 v).mem_nhds (one_mem _)))
  choose m hm using this
  refine ⟨fun v => (Kvc n v.1 (m v)).subgroupOf _, b, fun v => isOpen_congruenceSubgroup_subgroupOf _ _, h2, h3, fun k k1 k2 k3 => ?_⟩
  have := h4 ((y, 1)⁻¹ * k * (y, 1)) (by simp [k1]) (fun v => by
    obtain ⟨j, hj, e⟩ := k2 v
    obtain ⟨_, j', hj', e'⟩ := hm v _ hj
    refine ⟨j', hj', ?_⟩
    show (y.2 v)⁻¹ * k.1.2 v * y.2 v = _
    rw [e, show (y.2 v)⁻¹ * (C.fin v).s j = _ from e']; simp) (by simpa using k3)
  rw [rightTranslate_rightTranslate]; conv_rhs => rw [← this, rightTranslate_rightTranslate]
  congr 1; group
end SymplecticTransfer.E5
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.E5
open AdelicSymplecticBasics AdelicThetaCover E4
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
variable {l : LeviMeasureData F S0 n} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ} {FR : C.G → ℂ}
variable (C) in
def uR (ΦR : C.S) (FR : C.G → ℂ) (g : SAdicSymplecticGroup F S0 n) : ℂ := ωR C ΦR (C.lift g) (eA n F) * FR (C.lift g)
def one (M : Mps ψ n) : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1 := fun v => integralIndicatorSchwartz n v.1
def AA (l : LeviMeasureData F S0 n) (ΦR : C.S) (f : AdelicMetaplecticGroup C M → ℂ) (x0 : Ghf M) (x : AdelicMetaplecticGroup C M) : ℂ :=
  ωA C M ΦR (one M) x (eA n _) 0 * Wh C M l f (x * (1, x0))
end SymplecticTransfer.E5
end
end
