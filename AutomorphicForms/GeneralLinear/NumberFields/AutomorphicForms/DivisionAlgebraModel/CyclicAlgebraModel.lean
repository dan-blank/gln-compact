import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.DivisionAlgebraModel.ModelSteps

open NumberField IsDedekindDomain RamanujanSelberg

namespace GeneralLinearForms.JacquetLanglandsSteinberg
open GeneralLinearForms.RankinSelbergDefinitions SteinbergForms SteinbergForms.Hasse

theorem cyc_model (aw : St_away) (tp : St_top) (cj : EisensteinConjugacyClasses) [Base] [AdeleTopologyProperties F] (iw : IwahoriCosetRulesAllPlaces F) (nu' : St_nu F) (S : Finset (Pl F)) (hS : ∀ v, v ∈ S ↔ (ℓ : 𝓞 F) ∈ v.asIdeal) :
    ∃ (D : Type) (_ : DivisionRing D) (_ : Algebra F D), Algebra.IsCentral F D ∧ Module.finrank F D = n ^ 2 ∧
      Nonempty (Statement.Presentation n ℓ F D) ∧ Nonempty (Model n S D) := by
  obtain ⟨a, h⟩ := exists_param
  choose norm opp ram using h
  obtain ⟨v, m, e⟩ : ∃ v : Pl F, (ℓ : 𝓞 F) ∈ v.asIdeal ∧ ord v a = 1 :=
    have ⟨v, h⟩ := exists_over F ℓ
    (ram v h).elim (fun e => ⟨bar F • v, nat_mem_smul.2 h, by rw [opp v h, e]; rfl⟩) (⟨v, h, ·⟩)
  obtain ⟨D, _, _, _, rfl⟩ := exists_cyclic (fun v => (em' _).imp (norm v) fun m => ⟨m, ram v m⟩) m e
  have z := Cyclic.param_ne_zero (B := D)
  have z' := (map_ne_zero (bar F)).2 z
  have hn : 1 ≤ n := Nat.succ_pos _
  have use := fun P (h : Cyc P) => h D S (nu' n hn S) (fun v => iw v n hn) hS (fun v hv => norm v fun m => hv ((hS v).2 m)) fun v hv => ram v ((hS v).1 hv)
  obtain ⟨A, r, hr, c, snd, sc, nr⟩ := use _ aw
  obtain ⟨on, di, cp⟩ := use _ tp A r hr c sc
  obtain ⟨fw, bw⟩ := use _ cj A r hr
  refine ⟨D, _, _, inferInstance, Cyclic.finrank_eq, ⟨Fact.out, M, ofM, finrank_M, frob, orderOf_frob, frob_spec, _, _, Cyclic.gen_mul, Cyclic.gen_pow,
    fun v m => ?_, fun v m => (valuation_eq (mul_ne_zero z z')).trans ?_, fun v m => nonempty_splitting (Alg.equivOf (splits_iff.2 (norm v m)).some).symm.toAlgHom⟩,
    ⟨⟨A, r, c, on, fun x => (hr x).1, snd, sc, di, cp, nr, fw, fun δ h => (bw δ h).1, fun δ δ₁ h => (bw δ h).2.1 δ₁, fun δ d h => (bw δ h).2.2 d⟩⟩⟩
  · rw [valuation_eq z]; obtain e | e := ram v m <;> simp only [e, neg_neg, true_or, or_true]
  · rw [ord_mul z z', ord_bar, opp v m]; simp

end GeneralLinearForms.JacquetLanglandsSteinberg
