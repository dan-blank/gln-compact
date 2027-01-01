import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.LocalTranslates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi IsTrivialOffPlaces Cong SimpleSupercuspidalTypeProps)
open GeneralLinearForms.Main.Top Base GeneralLinearForms.Proofs₂.LocalWhittakerTest
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl (norm_sum_le_ultrametric)
namespace Loc
variable {k : Type} [Field k] [NumberField k] {n m : ℕ}
variable [AdeleTopologyProperties k] (D : Data k n)

structure Fam (J : ∀ v : Pl k, Set (AdicGeneralLinear v (m + 1))) (f : D.u.adicCompletion k → ∀ v : Pl k, AdicGeneralLinear v (m + 1) → ℂ) : Prop where
  lf : ∀ τ ≠ 0, ∀ v, LF v (J v) (f τ v)
  onL : ∀ τ, ∀ v ∈ D.L, f τ v = unit v (iwahoriSet₅ v (m + 1))
  typ : ∀ τ u x g, InJ D.u₀ D.δ u x → f τ D.u₀ (g * x) = chi D.u₀ D.δ D.ϖ u x * f τ D.u₀ g
  conditionAtPlace : J D.u = KO D.u (m + 1) ∧ ∀ τ, f τ D.u = fK m D.u τ
  oth : ∀ τ v, v ∉ D.L → v ≠ D.u → v ≠ D.u₀ → f τ v = fK m v 1
  ind : ∀ τ v, v ≠ D.u → f τ v = f 1 v
lemma ex_fam (hm : 2 ≤ m + 1) (h : ∀ v ∈ D.L, LF v (iwahoriSet₅ v (m + 1)) (unit v (iwahoriSet₅ v (m + 1)))) : ∃ J f, Fam (m := m) D J f := by
  obtain ⟨J₀, f₀, a, b, -⟩ := ex_type hm D.typ.1 D.typ.2
  obtain ⟨-, h0, hu, ne, -⟩ := D.sets
  rw [Finset.mem_sdiff] at h0 hu
  refine ⟨Function.update (fun v => if v ∈ D.L then iwahoriSet₅ v _ else ↑(KO v (m + 1))) D.u₀ J₀, fun τ => Function.update
    (Function.update (fun v => if v ∈ D.L then unit v (iwahoriSet₅ v _) else fK m v 1) D.u₀ f₀) D.u (fK m D.u τ), fun τ hτ v => ?_, fun τ v hv => ?_,
    fun τ => by simpa [ne.symm] using b, ⟨by simp [ne, hu.2], by simp⟩, fun τ v x y z => by simp [x, y, z], fun τ v y => by simp [y]⟩
  · by_cases y : v = D.u
    · subst y; simpa [ne, hu.2] using lf_KO_fK hτ
    by_cases z : v = D.u₀
    · subst z; simpa [y] using a
    by_cases x : v ∈ D.L
    · simpa [x, y, z] using h v x
    · simpa [x, y, z] using lf_KO_fK one_ne_zero
  · have y : v ≠ D.u := fun e => hu.2 (e ▸ hv)
    have z : v ≠ D.u₀ := fun e => h0.2 (e ▸ hv)
    simp [hv, y, z]

variable {D}
lemma rightCondition_act {μ : G k m →₀ ℂ} (hμ : ∀ y ∈ μ.support, IsTrivialOffPlaces D.L y) {τ φ} (h : D.RightConditionsAtPlaces τ φ) (hL : ∀ v ∈ D.L, Fix v (finitePlaceEmbedding v) (iwahoriSet₅ v m) (act μ φ)) : D.RightConditionsAtPlaces τ (act μ φ) :=
  ⟨fun u x g e => act_rt' (fun y hy => (hμ y hy).2 _ (Finset.mem_sdiff.1 D.sets.2.1).2) (fun g => h.1 u x g e) g, hL,
    act_fix (fun y hy => (hμ y hy).2 _ (Finset.mem_sdiff.1 D.sets.2.2.1).2) h.2.2.1,
    fun v a b c d => act_fix (fun y hy => (hμ y hy).2 _ b) (h.2.2.2 v a b c d)⟩
lemma ex_lev (hm : 2 ≤ m) (o : ∀ v : Pl k, iwahoriSet₅ v m ∈ 𝓝 1) {μ : G k m →₀ ℂ} (hμ : ∀ y ∈ μ.support, IsTrivialOffPlaces D.L y) :
    ∃ M, IsModulus₂ D.S M ∧ ∀ τ φ, D.RightConditionsAtPlaces τ φ → D.FixU M τ (act μ φ) := by
  obtain ⟨M, hM, h⟩ := exists_mod D.S (fun v => {x : AdicGeneralLinear v m | v ≠ D.u → ∀ τ φ, D.RightConditionsAtPlaces τ φ → ∀ g, act μ φ (g * finitePlaceEmbedding v x) = 1 * act μ φ g}) fun v hv => by
    have V : {x : AdicGeneralLinear v m | v ≠ D.u → ∀ τ φ, D.RightConditionsAtPlaces τ φ → ∀ g, φ (g * finitePlaceEmbedding v x) = 1 * φ g} ∈ 𝓝 1 := by
      by_cases x : v ∈ D.L
      · exact mem_of_superset (o v) fun y hy _ τ φ r g => (r.2.1 v x y hy g).trans (one_mul _).symm
      by_cases z : v = D.u₀
      · subst z
        obtain ⟨-, -, -, -, b⟩ := ex_type hm D.typ.1 D.typ.2
        exact mem_of_superset b fun y ⟨u, hy, e⟩ _ τ φ r g => e ▸ r.1 u y g hy
      · exact mem_of_superset ((GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc.isOpen_integralGL₇ (adelic_analysis_basis_statement k) (adelicAnalysis_aux_three_holds k m) v).mem_nhds (one_mem _))
          fun y hy c τ φ r g => (r.2.2.2 v hv x c z y hy g).trans (one_mul _).symm
    refine mem_of_superset ((biInter_finset_mem μ.support).2 fun y _ =>
      (((continuous_const_mul (gv v y)⁻¹).mul_const (gv v y)).continuousAt (x := 1)).preimage_mem_nhds (by rw [mul_one, inv_mul_cancel]; exact V))
      fun x hx c τ φ r => act_right_equivariant fun y hy => by exact Set.mem_iInter₂.1 hx y hy c τ φ r
  refine ⟨M, hM, fun τ φ r y g a b c => fix_on D.S _ a (fun v hv g => ?_) g⟩
  by_cases e : v = D.u
  · subst e; exact act_fix (fun y hy => (hμ y hy).2 _ (Finset.mem_sdiff.1 D.sets.2.2.1).2) r.2.2.1 _ c g
  · have := b v (Finset.mem_erase.2 ⟨e, hv⟩)
    exact (h v hv _ this.1 this.2 e τ φ r g).trans (one_mul _)

variable {J : ∀ v : Pl k, Set (AdicGeneralLinear v (m + 1))} {f : D.u.adicCompletion k → ∀ v : Pl k, AdicGeneralLinear v (m + 1) → ℂ}
end Loc
open Loc
end GeneralLinearForms.Steinberg
