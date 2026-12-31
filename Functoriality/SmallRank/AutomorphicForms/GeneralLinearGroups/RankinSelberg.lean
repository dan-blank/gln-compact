import Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.GlobalStatements
import Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
import Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
open NumberField Matrix Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory SymmetricPowerDeduction.Loc Lc
namespace Lt
theorem hecke_ex (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems) {x : Pt} {n : ℕ} {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) (s : ρ.Sph) :
    ∃ z : Fin n → ℂ, HeckeM ρ (fun a => (SymplecticTransfer.qv x.v : ℂ) ^ (-z a)) ∧ rec' x _ ρ = ∑ a, {un x (z a)} ∧
      sat (rec' x _ ρ) = ms fun a => (SymplecticTransfer.qv x.v : ℂ) ^ (-z a) := by
  have u := sup_unr ((P.cas x _ ρ g).1 s)
  obtain ⟨w, h⟩ := exists_hasBorelExponent W P g (u.symm ▸ (P.cas x _ ρ g).1 s)
  have e := u.symm.trans (support_eq_sum_of_hasBorelExponent W P g h)
  refine ⟨_, ⟨s, _, (h.emb g rho_borel).subquotient_of_embedding, fun _ => rfl⟩, e, ?_⟩
  rw [e, sat_sum]
  have : (SymplecticTransfer.qv x.v : ℂ) = x.q := by exact_mod_cast q_eq x
  rw [this]
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem unitaryIso_refl (π : Cusp K (Fin n)) : LocalHarmonicAnalysis.CuspIsometricEquivalent π π :=
  ⟨π.1, LinearMap.id, π.ne, le_rfl, π.rinv, fun _ h => ⟨h, fun _ => rfl⟩, fun _ _ _ _ _ _ => rfl⟩
theorem tw_zero (π : Cusp K (Fin n)) : π.twAbs 0 = π := Subtype.ext (by
  rw [Cusp.twAbs_val]
  convert Submodule.map_id π.1
  ext f g; simp [mulFn])
end
end Lt
open Lt CharactersWithLocalConditions
theorem Lt.nz (C3 : CogdellRankinSelbergNonvanishing) {K : SymmetricPowerDeduction.TotallyRealSubfield} {n m : ℕ} {π : Cusp K.K (Fin n)} {π' : Cusp K.K (Fin m)} {P Pd ε}
    (m0 : 0 < m) (mn : m ≤ n) (u : π.Unitary) (u' : π'.Unitary)
    (h : ∀ v, HasPairLAndEpsilonFactors (π.loc v) (π'.loc v) (psi (pt K v)) (P v) (Pd v) (ε v)) {Q f} (F : RankinSelbergFunctionalEquation₅ π π' P Pd ε Q f)
    (dQ : Differentiable ℂ Q) (Q1 : ∀ s : ℂ, 1 < s.re → Q s ≠ 0) {s : ℂ} (hs : 1 ≤ s.re) (q : Q s ≠ 0) : f s ≠ 0 := by
  obtain ⟨g, df, -, ⟨x, c⟩, -⟩ := F
  have me : ∀ s, MeromorphicAt (fun s => f s / Q s) s := fun s =>
    (df.analyticAt s).meromorphicAt.div (dQ.analyticAt s).meromorphicAt
  have := C3 K n m π π' P Pd ε _ m0 mn u u' h (fun s _ => me s) ⟨max x 1, fun s hs => by
    obtain ⟨a, a1, a2⟩ := c s ((le_max_left _ _).trans_lt hs)
    have := Q1 s ((le_max_right _ _).trans_lt hs)
    exact ⟨a, a1, by rw [div_mul_eq_mul_div, a2]; field_simp; simp⟩⟩ s hs
  intro e
  refine absurd ((tendsto_zero_iff_meromorphicOrderAt_pos (me s)).1 ?_) this.not_gt
  have := (df.continuous.continuousAt.div dQ.continuous.continuousAt q).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {s}ᶜ))
  simp only [Pi.div_apply, e, zero_div] at this
  exact this
theorem Lt.functionalEquation_swap₂ {K : SymmetricPowerDeduction.TotallyRealSubfield} {n m : ℕ} {π : Cusp K.K (Fin n)} {π' : Cusp K.K (Fin m)} {P Pd ε Q f}
    (F : RankinSelbergFunctionalEquation₅ π π' P Pd ε Q f) : RankinSelbergFunctionalEquation₅ π' π P Pd ε Q f := by
  have : tR π' π = tR π π' := funext fun w => laws_real.tensorComm₂ _ _
  unfold RankinSelbergFunctionalEquation₅; rw [this]; exact F
theorem rs (M : LocalHarmonicAnalysis.MultiplicityOne₃) (C1 : CogdellRankinSelbergNiceUnequalRank) (C2 : CogdellRankinSelbergNiceEqualRank) (C3 : CogdellRankinSelbergNonvanishing) : RS := by
  intro K π π' P Pd ε h
  suffices H : ∃ f Q, RankinSelbergFunctionalEquation₅ π.1.2 π'.1.2 P Pd ε Q f ∧ (((∀ t : ℝ, π.dual ≠ π'.abs t) ∧ Q = 1 ∧ Strip f) ∨
      ∃ t : ℝ, π.dual = π'.abs t ∧ f (t * Complex.I) ≠ 0 ∧
        Q = fun s => (s - t * Complex.I) * (s - 1 - t * Complex.I)) ∧ ∀ s : ℂ, 1 ≤ s.re → f s ≠ 0 by
    obtain ⟨f, Q, ⟨g, df, dg, ⟨x, c⟩, ⟨x', c'⟩, e⟩, k, z⟩ := H
    refine ⟨f, g, Q, max x x', df, dg, k, fun s hs => ?_, e, z⟩
    obtain ⟨a, a1, a2⟩ := c s ((le_max_left _ _).trans_lt hs)
    obtain ⟨b, b1, b2⟩ := c' s ((le_max_right _ _).trans_lt hs)
    exact ⟨a, b, a1, b1, a2, b2⟩
  have iff : ∀ t : ℝ, π.dual = π'.abs t ↔ (⟨_, π.1.2.dual⟩ : Σ n, Cusp K.K (Fin n)) =
      ⟨_, π'.1.2.twAbs (t * Complex.I)⟩ := fun t => by
    rw [← π.dual_val, ← π'.abs_val]; exact Subtype.ext_iff
  simp only [Ne, iff]
  clear iff
  obtain ⟨⟨n, π⟩, hn, u⟩ := π
  obtain ⟨⟨m, π'⟩, hm, u'⟩ := π'
  dsimp only at *
  have o : ∀ s : ℂ, (1 : ℂ → ℂ) s ≠ 0 := fun _ => one_ne_zero
  rcases lt_trichotomy m n with l | rfl | l
  · obtain ⟨f, F, b⟩ := C1 K n m π π' P Pd ε hm l u u' fun v => by
      rcases h v with h | h | ⟨h, -⟩
      exacts [h.2, by omega, by omega]
    exact ⟨f, 1, F, .inl ⟨fun t e => l.ne' (Sigma.mk.inj e).1, rfl, b⟩, fun s hs =>
      nz C3 hm l.le u u' h F (differentiable_const _) (fun s _ => o s) hs (o s)⟩
  · obtain ⟨c1, c2⟩ := C2 K m π π' P Pd ε hm u u' fun v => by
      rcases h v with h | h | ⟨_, h⟩
      exacts [by omega, by omega, h]
    by_cases e : ∃ t : ℝ, π.dual = π'.twAbs (t * Complex.I)
    · obtain ⟨t, e⟩ := e
      obtain ⟨f, F, z0, z1⟩ := c2 t (e ▸ unitaryIso_refl _)
      have k : ∀ s : ℂ, 1 ≤ s.re → s ≠ 1 + t * Complex.I →
          (s - t * Complex.I) * (s - 1 - t * Complex.I) ≠ 0 := fun s hs e => mul_ne_zero
        (fun e => by have := congrArg Complex.re e; simp at this; linarith) fun e' => e (by linear_combination e')
      refine ⟨f, _, F, .inr ⟨t, by rw [e], z0, rfl⟩, fun s hs => ?_⟩
      by_cases e1 : s = 1 + t * Complex.I
      · exact e1 ▸ z1
      · exact nz C3 hm le_rfl u u' h F (by fun_prop) (fun s hs => k s hs.le fun e => by simp [e] at hs) hs (k s hs e1)
    · obtain ⟨f, F, b⟩ := c1 fun t i => e ⟨t, M _ _ _ _ i⟩
      exact ⟨f, 1, F, .inl ⟨fun t e' => e ⟨t, eq_of_heq (Sigma.mk.inj e').2⟩, rfl, b⟩, fun s hs =>
        nz C3 hm le_rfl u u' h F (differentiable_const _) (fun s _ => o s) hs (o s)⟩
  · have h' : ∀ v, LEpsilonFactorsOfLt (π'.loc v) (π.loc v) (psi (pt K v)) (P v) (Pd v) (ε v) := fun v => by
      rcases h v with h | h | ⟨h, -⟩
      exacts [by omega, h.2, by omega]
    obtain ⟨f, F, b⟩ := C1 K m n π' π P Pd ε hn l u' u h'
    exact ⟨f, 1, functionalEquation_swap₂ F, .inl ⟨fun t e => l.ne (Sigma.mk.inj e).1, rfl, b⟩, fun s hs =>
      nz C3 hn l.le u' u (fun v => .inl ⟨l, h' v⟩) F (differentiable_const _) (fun s _ => o s) hs (o s)⟩
end AutomorphicRepresentationsGL
