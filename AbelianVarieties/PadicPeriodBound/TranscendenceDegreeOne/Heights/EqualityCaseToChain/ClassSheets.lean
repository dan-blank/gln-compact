import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.EqualityCaseToChain
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.TwoModulesDistance
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.CancellationEnv

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt X
namespace FP
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
  [Fact l.Prime] {s : Bse c p} {ϱ : ℕ} (T : GaloisSheetClassesAndTurns s.π s.lam ϱ) {Λ : s.π.Loc} (o : ∀ j, Function.Surjective (Λ.sh j)) (a : Fin T.m)
theorem log_natCast_le_log_natCast {x y : ℕ} (h : x ≤ y) : Real.log x ≤ Real.log y := x.eq_zero_or_pos.elim (fun e => by simpa [e] using Real.log_natCast_nonneg y)
  fun e => Real.log_le_log (Nat.cast_pos.2 e) (Nat.cast_le.2 h)
variable (Λ) in
abbrev cS : ExponentialSizeIndexSets c.b where
  ι j := {q : Λ.Sh.ι j // (∃ q', T.cl j (Λ.sh j q') = a) → T.cl j (Λ.sh j q) = a}
  ne j := (Classical.em (∃ q', T.cl j (Λ.sh j q') = a)).elim (fun h => ⟨⟨_, fun _ => h.choose_spec⟩⟩) fun h => ⟨⟨Classical.arbitrary _, fun u => (h u).elim⟩⟩
  small := Λ.Sh.small.imp fun _ h => h.mono fun j h => le_trans (log_natCast_le_log_natCast (card_subtype_le _)) h
include o in
theorem classSheets_class_and_card : ∀ᶠ j in c.UU, ∀ a, (∀ q : (cS T Λ a).ι j, T.cl j (Λ.sh j q.1) = a) ∧ card ((cS T Λ a).ι j) * T.m = card (c.X j).G := T.cls.mono fun j h a => by
  have e : ∃ q', T.cl j (Λ.sh j q') = a := by
    obtain ⟨σ, u⟩ := Set.nonempty_of_ncard_ne_zero (left_ne_zero_of_mul ((h a).1.trans_ne card_ne_zero))
    obtain ⟨q, rfl⟩ := o j σ
    exact ⟨q, u⟩
  refine ⟨fun q => q.2 e, ?_⟩
  rw [← (h a).1, ← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
  exact congrArg (· * _) (Nat.card_congr ((Equiv.ofBijective _ ⟨(Λ.sh j).2, o j⟩).subtypeEquiv fun q => ⟨fun u => u e, fun u _ => u⟩))
theorem cL_ex : ∃ ψ e, ∃ Λ' : s.π.Loc, Λ' = ⟨cS T Λ a, fun j => (Function.Embedding.subtype _).trans (Λ.sh j), Λ.o, Λ.a, Λ.w, ψ, Λ.N,
    ⟨T.m, (classSheets_class_and_card T o).mono fun _ h => ((mul_comm _ _).trans (h a).2).ge⟩, Λ.tame, e⟩ := s.loc.1 _ _ _ _ _ _ _ _ (Λ.eq.mono fun _ h u => (h.2 u).2)
abbrev cL : s.π.Loc := ⟨cS T Λ a, fun j => (Function.Embedding.subtype _).trans (Λ.sh j), Λ.o, Λ.a, Λ.w, (cL_ex T o a).choose, Λ.N,
    ⟨T.m, (classSheets_class_and_card T o).mono fun _ h => ((mul_comm _ _).trans (h a).2).ge⟩, Λ.tame, (cL_ex T o a).choose_spec.choose⟩
def rtE {j : ℕ} (h : c.AffineMapsAtLevel j) : Equiv.Perm (c.F₁.ι j) := ((c.eF j).trans ((Equiv.mulRight (PeriodBoundGradedLattices.unitOrOne₂ h)).trans (c.eF j).symm)).prodCongr (.refl _)

theorem class_sheets_index_map_property {b : Base} {ι ν : ExponentialSizeIndexSets b} (ρ : RenamingFamily ν) (t : ∀ j, ι.ι j → ν.ι j) : IsConstantOnFibres (G := CoverAuxTypeFamily) (fun j x => (equivFin _ (t j x) : ℕ)) fun j x => ρ j (t j x) :=
  fun j _ _ e => congrArg (ρ j) ((equivFin _).injective (Fin.ext e))
end FP
end TranscendenceDegreeOne.E
