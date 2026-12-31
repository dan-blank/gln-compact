import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.CoefficientSystems
import Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.Lemmas

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

set_option linter.unusedSectionVars false
namespace AutomorphyLifting
namespace IntegralAutomorphicCongruence
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
noncomputable section

theorem exists_isFrob_trace_red_ne {L : Fld} [NumberField L] (hSD : TaylorWilesLevels.SplitDense) {F : Fld} {T : Finset (Ideal Zb)}
    (hCM : PolarisedDeformation.CM F L) {a l : ℕ} [Fact l.Prime] {r r' : Rep a (Ol l)} (hr : IsRep (Gal L) r)
    (hr' : IsRep (Gal L) r') (Q : Finset (Pl L)) (hnc : ¬ _root_.TameTaylorWilesSystems.HasSameResidualTraces L (red r) r') :
    ∃ (w : Pl L) (P : Ideal Zb) (φ : G), Gd F T w ∧ Ov w P ∧ (∀ w' ∈ Q, Apart F w w') ∧ (l : Zb) ∉ P ∧
      IsFrob L P φ ∧ (red r' φ⁻¹).val.trace ≠ (red r φ⁻¹).val.trace := by
  choose pw hpw hpm using fun w' : Pl L => ReducedTraces.exists_prime_mem w'
  let B : Finset ℕ := insert l (Q.image pw)
  let d : G → Ql l := fun g => (gen r' g).val.trace - (gen r g).val.trace
  let Z : Set G := {g | g ∈ Gal L → (red r' g).val.trace = (red r g).val.trace}
  have hZ : Z = (↑(Gal L) ∩ d ⁻¹' (Metric.ball (0 : Ql l) 1)ᶜ)ᶜ := by
    ext g
    simp only [Z, d, Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_preimage,
      Metric.mem_ball, dist_zero_right, not_and, not_not, SetLike.mem_coe, ReducedTraces.trace_red, ReducedTraces.trace_gen,
      ReducedTraces.res_eq_iff]
  have hd : ContinuousOn d (Gal L) := by
    have htr : Continuous fun M : Matrix (Fin a) (Fin a) (Ql l) => M.trace := continuous_id.matrix_trace
    exact (htr.comp_continuousOn hr'.2).sub (htr.comp_continuousOn hr.2)
  have hopen : IsOpen (Gal L : Set G) := by
    haveI := hCM.fd
    exact IntermediateField.fixingSubgroup_isOpen L
  have hZc : IsClosed Z := by
    rw [hZ, isClosed_compl_iff]
    exact hd.isOpen_inter_preimage hopen (IsUltrametricDist.isClosed_ball _ _).isOpen_compl
  by_contra hno
  push Not at hno
  apply hnc
  intro g hg
  refine hSD F L T B Z hCM hZc (fun w P φ hw hP hB hφ => ?_) hg (SetLike.mem_coe.2 hg)
  intro hφL
  exact hno w P φ hw hP (fun w' hw' => ReducedTraces.apart_of (hpm w') fun hmem =>
    hB (pw w') (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw')) (hpw w') ((ReducedTraces.natCast_mem_iff_of_over hP _).2 hmem))
    (hB l (Finset.mem_insert_self _ _) Fact.out) hφ

variable {l : ℕ} [Fact l.Prime] {a : ℕ} {K : Fld} [NumberField K]
  (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) {ι : Ql l ≃+* ℂ} {wt : (K →+* ℂ) → Fin a → ℤ} (𝒟 : UD0 𝒢 ι wt)
  {Q : Finset (Pl K)} {J : ∀ w : Pl K, Subgroup (Gv w a)} {η : ∀ w : Pl K, Gv w a → Ql l}

theorem norm_le_of {z : Ql l} (h : ‖z - 1‖ < 1) : ‖z‖ ≤ 1 := by
  have e : z = (z - 1) + 1 := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.le ?_)
  simp

abbrev GoodPlaceFrobeniusPair (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) (Q : Finset (Pl K)) : Type :=
  {p : Pl K × Ideal Zb × G // Good 𝒢 Q p.1 ∧ Ov p.1 p.2.1 ∧ IsFrob K p.2.1 p.2.2}

end
end IntegralAutomorphicCongruence
end AutomorphyLifting
