import Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.ResidualFormsOperators
import Functoriality.SmallRank.GaloisRepresentations.TaylorWilesSystems.IwahoriLevelTypes
import Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.LocalisedEigenvalues
import Functoriality.SmallRank.GaloisRepresentations.TaylorWilesSystems.Augmentation
import Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.LocalisedConstituents
import Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.GroupRingCharacters
import Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData
import Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.SphericalAtGoodPlaces
import Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.ChangeOfCoefficients
import Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.Main
namespace AutomorphyLifting
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.HeckeModuleSystems
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace AutomorphicTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : AutomorphicTaylorWilesLevelData c)
lemma comm_T (i : Fin d.q) (h : Gv (d.w i) c.a) (j : d.JT) :
    Commute (c.SphericalHeckeOperator (kl c.l) j.1.1.1) (c.D.tr (d.w i) (kl c.l) c.ι h) :=
  doubleCoset_hecke_comm_of_comm _ _ _ _ _ _ fun x => tr_comm c.D _ _ j.1.2.1 (d.taylorWiles_place_good i) (j.2 _ (d.w_mem i)) x h
lemma comm_V (i m : Fin d.q) (hne : i ≠ m) (h : Gv (d.w i) c.a) :
    Commute (d.ReducedVOperator m) (c.D.tr (d.w i) (kl c.l) c.ι h) := by
  rw [reducedVOperator_eq_Vop, TaylorWilesLevels.Vop]
  refine Commute.sum_left _ _ _ fun j _ => Commute.smul_left ?_ _
  exact doubleCoset_hecke_comm_of_comm _ _ _ _ _ _ fun x => tr_comm c.D _ _ (d.taylorWiles_place_good m) (d.taylorWiles_place_good i) (d.w_apart m i hne) x h
lemma translate_mem_GG_of_notMem (i : Fin d.q) (B : Finset (Fin d.q)) (hi : i ∉ B) (h : Gv (d.w i) c.a) :
    ∀ m ∈ d.GG B, c.D.tr (d.w i) (kl c.l) c.ι h m ∈ d.GG B := by
  rintro m ⟨h1, h2⟩
  refine ⟨(Submodule.mem_iInf _).2 fun j => gen_comm (d.comm_T i h j) ((Submodule.mem_iInf _).1 h1 j), ?_⟩
  refine (Submodule.mem_iInf _).2 fun m' => (Submodule.mem_iInf _).2 fun hm' => ?_
  exact gen_comm (d.comm_V i m' (fun e => hi (e ▸ hm')) h)
    ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 h2 m') hm')
lemma eig (k : c.κ) (i : Fin d.q) (B : Finset (Fin d.q)) : ∀ j ≤ c.a, ∃ N : ℕ,
    ∀ m ∈ c.D.S c.Δ (fun g => (c.τ k g).map (rs c.E)) (insert (d.w i) (B.image d.w))
        (Function.update d.bQ (d.w i) fun x => x.val) 1 ⊓ d.GG B,
      ((∑ S ∈ Finset.univ.powersetCard j, hkR (c.D.tr (d.w i) (kl c.l) c.ι) (IwahoriSubgroup₃ (d.w i) c.a)
        (IwahoriSubgroup₃ (d.w i) c.a) 1 (diagonalPowerOnSet (d.ϖ (d.w i)) S) - (d.β i).esymm j • 1 :
          Module.End (kl c.l) (c.Γ → c.ι → kl c.l)) ^ N) m = 0 := by
  obtain ⟨k₀, x₀, ho, hc⟩ := c.ex
  have hB : B.image d.w ⊆ d.TaylorWilesPlaceFinset := Finset.image_subset_image (Finset.subset_univ _)
  have H := eigHyp c.l c.a c.E c.F c.L c.T c.ρb c.Γ c.U c.Δ c.D c.ι (c.τ k₀) (c.𝒜 k₀)
    (d.TaylorWilesPlaceFinset.erase (d.w i)) d.bQ (d.w i) (d.Q.P i) (d.Q.φ i) (d.ϖ (d.w i)) c.unif d.N c.res
    (d.adm _ (Finset.erase_subset _ _) _ fun j _ => ⟨d.monotone_bQ j, d.bQ_lt_rank j⟩)
    (Finset.notMem_erase _ _) (d.taylorWiles_place_good i)
    (fun w' hw' => by
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hw'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h2
      exact d.w_apart i j fun e => h1 (e ▸ rfl))
    (d.taylorWiles_prime_lies_over i) (d.w_frob i) (d.ϖ_spec i).1.symm (d.ϖ_spec i).2 c.unif_spec d.hN
    ((pow_dvd_pow _ (by omega)).trans (d.w_norm i)) ⟨x₀, ho, hc⟩
  intro j hj
  obtain ⟨M, hM⟩ := H j hj
  refine ⟨M, fun m hm => hM m ⟨?_, (Submodule.mem_iInf _).2 fun j' => ?_⟩⟩
  · have h1 := hm.1
    have h2 : m ∈ AlgebraicForms₃ c.Δ (c.D.lev (insert (d.w i) (B.image d.w))
        (Function.update d.bQ (d.w i) fun x => x.val)) (fun g => (c.τ k g).map (rs c.E)) := by
      rwa [forms_trivialCharacter_eq_algebraicForms₂] at h1
    rw [forms_trivialCharacter_eq_algebraicForms₂]
    have hle : ∀ u ∈ c.D.lev (insert (d.w i) (d.TaylorWilesPlaceFinset.erase (d.w i)))
        (Function.update d.bQ (d.w i) fun x => x.val), u ∈ c.U ∧
        u ∈ c.D.lev (insert (d.w i) (B.image d.w)) (Function.update d.bQ (d.w i) fun x => x.val) := by
      intro u hu
      obtain ⟨hU, hP⟩ := (mem_lev c.D _ _ u).1 hu
      refine ⟨hU, (mem_lev c.D _ _ u).2 ⟨hU, fun w' hw' => hP w' ?_⟩⟩
      rw [Finset.insert_erase (d.w_mem i)]
      exact Finset.insert_subset (d.w_mem i) hB hw'
    refine ⟨h2.1, fun u hu x => ?_⟩
    obtain ⟨hU, hl⟩ := hle u hu
    have := h2.2 u hl x
    show (c.τ k₀ u).map (rs c.E) *ᵥ m (x * u) = m x
    rw [← τ_cong k k₀ hU]
    exact this
  · have hj' : ∀ w' ∈ d.TaylorWilesPlaceFinset, Apart c.F j'.1.1 w' := fun w' hw' => j'.2.2.2.2 w' (by
      rw [Finset.insert_erase (d.w_mem i)]; exact hw')
    have h := (Submodule.mem_iInf _).1 hm.2.1 ⟨⟨j'.1, j'.2.1, j'.2.2.1, j'.2.2.2.1⟩, hj'⟩
    rw [c.a0_spec] at h
    exact h
lemma step (k : c.κ) (i : Fin d.q) (B : Finset (Fin d.q)) (hi : i ∉ B) :
    Set.BijOn (d.ParahoricToSphericalTrace i) (d.LL k (insert i B)) (d.LL k B) := by
  have hsub : B.image d.w ⊆ d.TaylorWilesPlaceFinset := Finset.image_subset_image (Finset.subset_univ _)
  have H := step_bij c.D (d.GG B) (b := d.bQ) (n := d.n i) (ϖ := d.ϖ (d.w i)) (β := d.β i)
    (α := d.αb i) (cc := d.cf i) (x := rs c.E (d.xv i)) (τ := fun g => (c.τ k g).map (rs c.E))
    (Q := B.image d.w) (w := d.w i) c.finIdx c.tw (LevelFormsLifting.rep_K c.D (c.𝒜 k)).1
    (LevelFormsLifting.inv_K c.D (c.𝒜 k) _ (d.taylorWiles_place_good i))
    (fun w' h => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
      exact d.taylorWiles_place_good j)
    (fun h => by
      obtain ⟨j, hj, e⟩ := Finset.mem_image.1 h
      exact hi (d.w_inj e ▸ hj))
    (d.taylorWiles_place_good i)
    (fun w' h => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
      exact d.w_apart i j fun e => hi (e ▸ hj))
    (d.parahoric_bQ_eq i) (d.norm_one i) (d.ϖ_spec i).2 (d.β_card i) rfl
    (LevelFormsLifting.S_fd c.D (c.𝒜 k) c.automorphicFormsBaseChange (d.admissible_insert_iwahori₄ (A := Ql c.l) i _ hsub) (fun _ _ _ _ _ => by simp))
    (fun h => d.translate_mem_GG_of_notMem i B hi h) (d.eig k i B) (d.residue_xv_eq_sum_esymm i) (d.sep i)
  have e : d.LL k (insert i B) = c.D.S c.Δ (fun g => (c.τ k g).map (rs c.E))
      (insert (d.w i) (B.image d.w)) d.bQ 1 ⊓ d.GG B ⊓
        (TaylorWilesLevels.Vop (c.D.tr (d.w i) (kl c.l) c.ι) (d.n i) (d.cf i) (d.ϖ (d.w i))).maxGenEigenspace
          (rs c.E (d.xv i)) := by
    rw [LL, Finset.image_insert, GG, GG, Finset.iInf_insert, ← reducedVOperator_eq_Vop]
    ext y
    simp only [Submodule.mem_inf]
    tauto
  rw [e]
  exact H
end AutomorphicTaylorWilesLevelData
end
end LR.HeckeModuleSystems
end
end AutomorphyLifting
namespace AutomorphyLifting
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.FixedVectorLifting
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.ResidualLifting
export _root_.TameTaylorWilesSystems (Adm Fv Iso Pl hk)
noncomputable section
open _root_.TameTaylorWilesSystems.SphericalAtGoodPlaces hiding S_le_Iso' eig
open _root_.TameTaylorWilesSystems.FormsBaseChangeConditions hiding span_residue_basis_eq_algebraicForms
open _root_.TameTaylorWilesSystems.ReductionIsomorphism hiding red_iso scale
open _root_.TameTaylorWilesSystems.CommonEigenvector₂ hiding exists_common_eigenvector₃ u_ne
open _root_.TameTaylorWilesSystems.CongruenceKernel hiding int_eig
open _root_.TameTaylorWilesSystems.HeckeStability hiding T_stab U_comm U_stab inv_Q lift_eig rep_Q
open _root_.TameTaylorWilesSystems.TriangularCharpoly hiding beta_eq
open _root_.TameTaylorWilesSystems.ResidualOperators₂ hiding S_fd residualForms_le_iwahoriFixed S_lift sphericalHecke_comm_residualForms sphericalHecke_mem_residualForms iwahoriHecke_mem_residualForms inv_K rep_K
open _root_.TameTaylorWilesSystems.IwahoriCharacters _root_.AutomorphyLifting.LR.CongruenceIsotypicEigenvalues _root_.TameTaylorWilesSystems.CgF _root_.TameTaylorWilesSystems.IntegralTwistedLevel _root_.TameTaylorWilesSystems.ReducedTraces _root_.TameTaylorWilesSystems.IntegralEigenvalues₂ _root_.AutomorphyLifting.LR.CongruenceBaseChange _root_.TameTaylorWilesSystems.HeckeOperatorCongruence _root_.AutomorphyLifting.LR.CongruenceReductionIso _root_.AutomorphyLifting.LR.CongruenceEigenvectors _root_.AutomorphyLifting.LR.IntegralEigenvalues₃ _root_.AutomorphyLifting.LR.HeckeStableSubspaces _root_.AutomorphyLifting.LR.EigenvalueComparison _root_.TameTaylorWilesSystems.OneDimHeckeRatio _root_.AutomorphyLifting.LR.LevelFormsLifting
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ}
  {Γ : Type} [Group Γ] {U Δ : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι]
theorem lift_fix (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1) {τ : Γ → Matrix ι ι (OE E)} (𝒜 : Aut D Δ E τ)
    {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ} {χ : ∀ w : Pl L, Fin a → Fv w → Ql l}
    (hQ : Adm F T Q b χ) {w : Pl L} (hwQ : w ∈ Q) (hb : b w = fun i => i.val)
    (hχ1 : ∀ w' ∈ Q, ∀ j y, Valued.v y = 1 → ‖χ w' j y - 1‖ < 1)
    (hq : (Ideal.absNorm w.asIdeal : kl l) = 1 ∨ a = 1) {ϖ : (Fv w)ˣ} (hϖ : Unif ϖ) (x : 𝒜.X)
    {ft : Γ → ι → Ol l} (hft : pf (Ol l).subtype ft ∈ 𝒜.V x ⊓ D.S Δ (fun g => (τ g).map (↑)) Q b χ)
    (h0 : pf (residue (Ol l)) ft ≠ 0) (Ls : Finset (Fin a)) (αb : kl l)
    (hnil : ∀ s ∈ Ls, ∃ M : ℕ, ((hkR (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 (diagonalPowerOnSet ϖ {s}) - αb • 1) ^ M)
      (pf (residue (Ol l)) ft) = 0) :
    ∃ (f : Γ → ι → Ql l) (co : Fin (a + 1) → Ol l),
      f ∈ 𝒜.V x ⊓ D.S Δ (fun g => (τ g).map (↑)) Q b χ ∧ f ≠ 0 ∧
      (∀ i : Fin (a + 1), residue (Ol l) (co i) ≠ 0 ∧
        hkR (D.tr w (Ql l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) (χ w)) (diagonalPowerOnSet ϖ (firstS a i)) f =
          (co i : Ql l) • f) ∧
      ∀ s ∈ Ls, residue (Ol l) (co s.succ) / residue (Ol l) (co s.castSucc) = αb := by
  have hχ' : ∀ j, IsTameChar w (χ w j) := (hQ.1 w hwQ).2.2.2
  set Sk := D.S Δ (fun g => (τ g).map (rs E)) Q b 1 with hSk
  have hfd : FiniteDimensional (kl l) Sk := S_fd D 𝒜 hFm hQ hχ1
  let W : Submodule (Ql l) (Γ → ι → Ql l) := 𝒜.V x ⊓ D.S Δ (fun g => (τ g).map (↑)) Q b χ
  let op : Finset (Fin a) → Module.End (kl l) (Γ → ι → kl l) := fun S =>
    hkR (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 (diagonalPowerOnSet ϖ S)
  have hiso : ∀ f ∈ Sk, f ∈ Iso (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) 1 := fun f hf => residual_forms_le_iwahori_invariants D 𝒜 hQ hwQ hb hf
  have hopst : ∀ S, ∀ f ∈ Sk, op S f ∈ Sk := fun S f hf => iwahori_hecke_mem_residual_forms D 𝒜 hQ hwQ hb _ hf
  have hopop : ∀ S S', ∀ f ∈ Sk, op S (op S' f) = op S' (op S f) := fun S S' f hf => by
    have h1 := op_mul (D.tr w (kl l) ι) hH1 hq ϖ (nS S) (nS S') (hiso f hf)
    have h2 := op_mul (D.tr w (kl l) ι) hH1 hq ϖ (nS S') (nS S) (hiso f hf)
    exact h1.trans (by rw [add_comm]; exact h2.symm)
  let Y : Submodule (kl l) (Γ → ι → kl l) :=
    { carrier := {v | ∃ g : Γ → ι → Ol l, pf (Ol l).subtype g ∈ W ∧ pf (residue (Ol l)) g = v}
      add_mem' := by
        rintro _ _ ⟨g, hg, rfl⟩ ⟨g', hg', rfl⟩
        exact ⟨g + g', by rw [mapCoeff_add]; exact W.add_mem hg hg', mapCoeff_add _ _ _⟩
      zero_mem' := ⟨0, by rw [mapCoeff_zero]; exact W.zero_mem, mapCoeff_zero _⟩
      smul_mem' := by
        rintro c _ ⟨g, hg, rfl⟩
        obtain ⟨ct, rfl⟩ := residue_surjective c
        refine ⟨ct • g, ?_, by rw [pf_smul]⟩
        rw [pf_smul]
        exact W.smul_mem _ hg }
  have hYS : ∀ v ∈ Y, v ∈ Sk := by
    rintro _ ⟨g, hg, rfl⟩
    exact red_mem D hQ hχ1 hg.2
  have hYst : ∀ S, ∀ v ∈ Y, op S v ∈ Y := by
    rintro S _ ⟨g, hg, rfl⟩
    refine ⟨hkR (D.tr w (Ol l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (ψO (χ w)) (diagonalPowerOnSet ϖ S) g, ?_, U_K D hχ' (hχ1 w hwQ) _ g⟩
    rw [U_Q D hχ']
    exact U_stab D 𝒜 hQ hwQ hb ϖ _ x hg
  let Oj : Ls → Module.End (kl l) (Γ → ι → kl l) := fun s => op {s.1}
  let Z : Submodule (kl l) (Γ → ι → kl l) := Y ⊓ ⨅ s, (Oj s).maxGenEigenspace ((fun _ => αb) s)
  have hZst : ∀ S, ∀ v ∈ Z, op S v ∈ Z := fun S v hv =>
    gen_stab Oj (fun _ => αb) Y (fun s => hYst _) (op S) (hYst S)
      (fun s f hf => hopop _ _ f (hYS f hf)) hv
  have hZS : ∀ v ∈ Z, v ∈ Sk := fun v hv => hYS v hv.1
  have hv0Z : pf (residue (Ol l)) ft ∈ Z := by
    refine ⟨⟨ft, hft, rfl⟩, (Submodule.mem_iInf _).2 fun s => ?_⟩
    obtain ⟨M, hM⟩ := hnil s.1 s.2
    exact (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨M, hM⟩
  haveI : FiniteDimensional (kl l) Z := Submodule.finiteDimensional_of_le (S₂ := Sk) hZS
  haveI : Nontrivial Z := Submodule.nontrivial_iff_ne_bot.2
    ((Submodule.ne_bot_iff _).2 ⟨_, hv0Z, h0⟩)
  let fo : Finset (Fin a) → Module.End (kl l) Z := fun S => (op S).restrict (hZst S)
  have hfo : ∀ S S', Commute (fo S) (fo S') := fun S S' =>
    LinearMap.ext fun v => Subtype.ext (hopop S S' v (hZS v v.2))
  obtain ⟨v', hv'0, hv'⟩ := CommonEigenvectors.common_eig fo hfo
  choose cS hcS' using hv'
  obtain ⟨v, hvZ⟩ := v'
  have hv0 : v ≠ 0 := fun e => hv'0 (Subtype.ext e)
  have hcS : ∀ S, hkR (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 (diagonalPowerOnSet ϖ S) v = cS S • v := fun S =>
    congrArg Subtype.val (hcS' S)
  have hvS : v ∈ Sk := hZS v hvZ
  have hvI := hiso v hvS
  have hαb : ∀ s ∈ Ls, cS {s} = αb := by
    intro s hs
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1
      ((Submodule.mem_iInf _).1 hvZ.2 ⟨s, hs⟩)
    have h1 : Oj ⟨s, hs⟩ v = cS {s} • v := hcS {s}
    rw [pow_eig _ _ _ h1] at hk
    have h2 := (smul_eq_zero.1 hk).resolve_right hv0
    by_contra hne
    exact pow_ne_zero _ (sub_ne_zero.2 hne) h2
  obtain ⟨g, hgW, hgv⟩ := hvZ.1
  have hfdS : FiniteDimensional (Ql l) (D.S Δ (fun g => (τ g).map ((↑) : OE E → Ql l)) Q b χ) := by
    obtain ⟨d, bs, ⟨-, hsp⟩, -⟩ := span_residue_basis_eq_forms D hFm 𝒜 hQ
    rw [← hsp]; exact FiniteDimensional.span_of_finite _ (Set.finite_range _)
  haveI : FiniteDimensional (Ql l) W := Submodule.finiteDimensional_of_le inf_le_right
  let A : Fin (a + 1) → Module.End (Ql l) (Γ → ι → Ql l) := fun i =>
    hkR (D.tr w (Ql l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) (χ w)) (diagonalPowerOnSet ϖ (firstS a i))
  have hst : ∀ i, ∀ f ∈ W, A i f ∈ W := fun i f hf => U_stab D 𝒜 hQ hwQ hb ϖ _ x hf
  let Wf : Unit → Submodule (Ql l) (Γ → ι → Ql l) := fun _ => W
  have hG : ∀ (i : Fin (a + 1)) (c : Ql l), (∃ f ∈ W, f ≠ 0 ∧ A i f = c • f) →
      (∃ co : Ol l, (co : Ql l) = c ∧ residue (Ol l) co = cS (firstS a i)) ∨ IsIntegralPreservingOperator Wf v (A i - c • 1) := by
    rintro i c ⟨f, hf, h0, he⟩
    have hn := int_eig D hFm 𝒜 hQ hχ' _ hf.2 h0 he
    let co : Ol l := ⟨c, mem_padicClosureIntegers_iff_norm_le_one₂.2 hn⟩
    by_cases hr : residue (Ol l) co = cS (firstS a i)
    · exact Or.inl ⟨co, rfl, hr⟩
    · exact Or.inr (Kp_sub_smul_one_of_residue_ne (AO := hkR (D.tr w (Ol l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (ψO (χ w)) (diagonalPowerOnSet ϖ (firstS a i)))
        (AK := hkR (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 (diagonalPowerOnSet ϖ (firstS a i)))
        (fun _ f hf => hst i f hf) (U_Q D hχ' _) (U_K D hχ' (hχ1 w hwQ) _) (hcS _) co hr)
  rcases NilpotentOfEigenvalues.ds A (fun i c => ∃ co : Ol l, (co : Ql l) = c ∧ residue (Ol l) co = cS (firstS a i)) (IsIntegralPreservingOperator Wf v)
    Kp_one_holds (fun _ _ => Kp_mul_of_Kp) _ W inferInstance le_rfl hst
    (fun i j f hf => U_comm D 𝒜 hQ hwQ hb hϖ i j hf.2) hG with ⟨f, hf, hf0, he⟩ | ⟨P, hP, hz⟩
  · choose c hc he' using he
    choose co hco hco' using hc
    refine ⟨f, co, hf, hf0, fun i => ⟨?_, by rw [hco]; exact he' i⟩, fun s hs => ?_⟩
    · rw [hco' i]; exact c_ne _ hH1 hq hvI hv0 hcS _
    · rw [hco', hco', ← hαb s hs]
      exact c_ratio _ hH1 hq hvI hv0 hcS s
  · exact (false_of_Kp_of_apply_eq_zero hP hgv (hz _ hgW) hv0).elim
end
end LR.FixedVectorLifting
end
end AutomorphyLifting
namespace AutomorphyLifting
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.HeckeModuleSystems.TaylorWilesLattices
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (mat mat_spec)
noncomputable section
structure Lat {c : Ctx} (d : AutomorphicTaylorWilesLevelData c) where
  DA : c.κ → ℕ
  bA : ∀ k, Fin (DA k) → c.Γ → c.ι → PolarisedDeformation.DiamondGroupRing c.E d.q d.N
  eQ : ∀ k, Matrix (Fin (DA k)) (Fin (DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
  CQ : ∀ k, Matrix (Fin (DA k)) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
  RQ : ∀ k, Matrix (Fin c.dd) (Fin (DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
  h1 : ∀ k (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A'),
    LinearIndependent A' (fun i => pf φ (bA k i)) ∧
    Submodule.span A' (Set.range fun i => pf φ (bA k i)) = d.AutomorphicTaylorWilesLevelForms k A' (φ.comp d.alg) (fun v j y => φ (d.χA v j y))
  h2 : ∀ k, RQ k * CQ k = 1 ∧ CQ k * RQ k = eQ k ∧ eQ k * eQ k = eQ k ∧
    eQ k ∈ Algebra.adjoin (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range fun j => mat (bA k) (d.OpQ _ d.alg d.χA j))
  h3 : ∀ k (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A'), IsCompleteNoetherianLocal₇ A' → IsLocalHom φ →
    Loc (maximalIdeal A') (d.OpQ A' (φ.comp d.alg) fun v j y => φ (d.χA v j y)) (fun j => φ (d.alg (d.aQ j)))
      (d.AutomorphicTaylorWilesLevelForms k A' (φ.comp d.alg) fun v j y => φ (d.χA v j y)) =
      ↑(Submodule.map (cb fun i => pf φ (bA k i)) (LinearMap.range (Matrix.toLin' ((CQ k).map φ))))
  h4 : ∀ k (j : d.JT), (RQ k * mat (bA k) (c.SphericalHeckeOperator _ j.1.1.1) * CQ k).map (PolarisedDeformation.aug c.E d.q d.N) = c.LocalisedHeckeMatrix₃ k j.1
  h5 : ∀ k k' (j : d.JT) r s, (RQ k * mat (bA k) (c.SphericalHeckeOperator _ j.1.1.1) * CQ k) r s -
    (RQ k' * mat (bA k') (c.SphericalHeckeOperator _ j.1.1.1) * CQ k') r s ∈ PolarisedDeformation.maximalIdealExtension c.E (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
namespace Lat
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂.Lat
variable {c : Ctx} {d : AutomorphicTaylorWilesLevelData c} (B : Lat d)
def pfA {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') : (c.Γ → c.ι → A) →+ (c.Γ → c.ι → A') where
  toFun := pf φ
  map_zero' := IntegralEigenvalues₂.mapCoeff_zero φ
  map_add' f g := by funext x i; simp [pf]
def LatticeOperatorMatrix (k : c.κ) (j : d.JT ⊕ Fin d.q) : Matrix (Fin (B.DA k)) (Fin (B.DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) :=
  mat (B.bA k) (d.OpQ _ d.alg d.χA j)
lemma span_eq (k : c.κ) : Submodule.span (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range (B.bA k)) = d.AutomorphicTaylorWilesLevelForms k _ d.alg d.χA :=
  (B.h1 k _ (RingHom.id _)).2
lemma OpQ_lattice_basis_mem_span (k : c.κ) (j : d.JT ⊕ Fin d.q) (i : Fin (B.DA k)) :
    d.OpQ _ d.alg d.χA j (B.bA k i) ∈ Submodule.span (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range (B.bA k)) := by
  rw [B.span_eq]
  refine d.OpQ_mem_SQ k _ _ _ (d.q2_adm (RingHom.id _)) j _ ?_
  show B.bA k i ∈ d.AutomorphicTaylorWilesLevelForms k _ d.alg d.χA
  rw [← B.span_eq]
  exact Submodule.subset_span ⟨i, rfl⟩
lemma cb_latticeOperatorMatrix_mulVec (k : c.κ) (j : d.JT ⊕ Fin d.q) {A' : Type} [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A')
    (z : Fin (B.DA k) → A') :
    cb (fun i => pf φ (B.bA k i)) ((B.LatticeOperatorMatrix k j).map φ *ᵥ z) =
      d.TaylorWilesOperatorsBaseChange A' φ j (cb (fun i => pf φ (B.bA k i)) z) := by
  have hc : ∀ i, d.TaylorWilesOperatorsBaseChange A' φ j (pfA φ (B.bA k i)) = pfA φ (d.OpQ _ d.alg d.χA j (B.bA k i)) := fun i =>
    (d.map_OpQ_apply d.alg d.χA φ j _).symm
  have hm := mat_map φ (pfA (c := c) φ) (fun c' x => IntegralEigenvalues₂.pf_smul φ c' x) (B.bA k) (B.h1 k A' φ).1
    (d.OpQ _ d.alg d.χA j) (d.TaylorWilesOperatorsBaseChange A' φ j) (B.OpQ_lattice_basis_mem_span k j) hc
  have hO' : ∀ i, d.TaylorWilesOperatorsBaseChange A' φ j (pfA φ (B.bA k i)) ∈ Submodule.span A' (Set.range fun i => pfA (c := c) φ (B.bA k i)) := by
    intro i
    have e : Submodule.span A' (Set.range fun i => pfA (c := c) φ (B.bA k i)) = d.AutomorphicBaseChangedLevelForms k A' φ := (B.h1 k A' φ).2
    rw [e]
    refine d.OpQ_mem_SQ k A' _ _ (d.q2_adm φ) j _ ?_
    rw [← show Submodule.span A' (Set.range fun i => pf φ (B.bA k i)) = _ from (B.h1 k A' φ).2]
    exact Submodule.subset_span ⟨i, rfl⟩
  have := mat_spec (fun i => pfA (c := c) φ (B.bA k i)) (d.TaylorWilesOperatorsBaseChange A' φ j) hO' z
  rw [hm] at this
  exact this
lemma e_C (k : c.κ) : B.eQ k * B.CQ k = B.CQ k := by
  rw [← (B.h2 k).2.1, Matrix.mul_assoc, (B.h2 k).1, Matrix.mul_one]
end Lat
end
end LR.HeckeModuleSystems.TaylorWilesLattices
end
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.HeckeModuleSystems.TaylorWilesLattices
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
export _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂ (chr prim)
end LR.HeckeModuleSystems.TaylorWilesLattices
end
end AutomorphyLifting
namespace AutomorphyLifting
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.HeckeModuleSystems.TaylorWilesLattices
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
export _root_.TameTaylorWilesSystems (cap)
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (io)
noncomputable section
namespace Lat
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂.Lat
variable {c : Ctx} {d : AutomorphicTaylorWilesLevelData c} (B : Lat d)
abbrev automorphicCharacterCombination (k : c.κ) (t : DiamondGroup c.l d.q d.N) : (Fin (B.DA k) → Ql c.l) →ₗ[Ql c.l] (c.Γ → c.ι → Ql c.l) :=
  cb fun i => pf (groupRingCharacterToField c.E t) (B.bA k i)
lemma cbt_injective (k : c.κ) (t : DiamondGroup c.l d.q d.N) : Function.Injective (B.automorphicCharacterCombination k t) :=
  cb_injective_of_linearIndependent _ (B.h1 k _ _).1
lemma range_cbt_eq_Sq (k : c.κ) (t : DiamondGroup c.l d.q d.N) :
    LinearMap.range (B.automorphicCharacterCombination k t) = d.AutomorphicBaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t) :=
  (range_basisCombination _).trans (B.h1 k _ _).2
lemma cbt_latticeOperatorMatrix_mulVec (k : c.κ) (t : DiamondGroup c.l d.q d.N) (j : d.JT ⊕ Fin d.q) (z : Fin (B.DA k) → Ql c.l) :
    B.automorphicCharacterCombination k t ((B.LatticeOperatorMatrix k j).map (groupRingCharacterToField c.E t) *ᵥ z) = d.TaylorWilesOperatorsBaseChange (Ql c.l) (groupRingCharacterToField c.E t) j (B.automorphicCharacterCombination k t z) :=
  B.cb_latticeOperatorMatrix_mulVec k j _ z
omit B in
lemma Sq_eq (k : c.κ) (t : DiamondGroup c.l d.q d.N) : d.AutomorphicBaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t) =
    c.D.S c.Δ (fun g => (c.τ k g).map (↑)) d.TaylorWilesPlaceFinset d.bQ (fun v j y => groupRingCharacterToField c.E t (d.χA v j y)) := by
  rw [AutomorphicTaylorWilesLevelData.AutomorphicBaseChangedLevelForms, AutomorphicTaylorWilesLevelData.AutomorphicTaylorWilesLevelForms, show (groupRingCharacterToField c.E t).comp d.alg = io c.E from groupRingCharacterToField_comp_algebraMap c.E t]
  rfl
omit B in
lemma taylorWiles_operator_mem_constituent (k : c.κ) (t : DiamondGroup c.l d.q d.N) (j : d.JT ⊕ Fin d.q) (x : (c.𝒜 k).X) {f : c.Γ → c.ι → Ql c.l}
    (hf : f ∈ (c.𝒜 k).V x) : d.TaylorWilesOperatorsBaseChange (Ql c.l) (groupRingCharacterToField c.E t) j f ∈ (c.𝒜 k).V x := by
  rcases j with j | i
  · have : Finite (Kx j.1.1.1 c.a ⧸ cap (Kx j.1.1.1 c.a) (Kx j.1.1.1 c.a) (diagonalPowerOnSet (c.unif j.1.1.1) (firstS c.a 1))) :=
      (c.finIdx c.L j.1.1.1 c.a (fun _ => 0) (fun _ => 0) (diagonalPowerOnSet (c.unif j.1.1.1) (firstS c.a 1))).1
    exact HeckeOperatorCongruence.tr_sub c.D j.1.1.1 ((c.𝒜 k).V x) (fun h f hf => (c.𝒜 k).stab x j.1.1.1 j.1.2.1 h f hf)
      (Kx j.1.1.1 c.a) 1 (diagonalPowerOnSet (c.unif j.1.1.1) (firstS c.a 1)) hf
  · rw [AutomorphicTaylorWilesLevelData.TaylorWilesOperatorsBaseChange, d.OpQ_inr, AutomorphicTaylorWilesLevelData.Vop, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun m _ => ?_
    rw [LinearMap.smul_apply]
    refine Submodule.smul_mem _ _ ?_
    have := (c.finIdx c.L (d.w i) c.a (d.bQ (d.w i)) (d.bQ (d.w i)) (diagonalPowerOnSet (d.ϖ (d.w i)) (lastIndices c.a m))).1
    exact HeckeOperatorCongruence.tr_sub c.D (d.w i) ((c.𝒜 k).V x) (fun h f hf => (c.𝒜 k).stab x (d.w i) (d.taylorWiles_place_good i) h f hf)
      (Par (d.w i) (d.bQ (d.w i))) _ (diagonalPowerOnSet (d.ϖ (d.w i)) (lastIndices c.a m)) hf
def AutomorphicCharacterEigenPiece (k : c.κ) (t : DiamondGroup c.l d.q d.N) (x : (c.𝒜 k).X) : Submodule (Ql c.l) (Fin (B.DA k) → Ql c.l) :=
  LinearMap.ker (Matrix.toLin' ((B.eQ k).map (groupRingCharacterToField c.E t)) - 1) ⊓ ((c.𝒜 k).V x).comap (B.automorphicCharacterCombination k t)
lemma mem_Pc_iff {k : c.κ} {t : DiamondGroup c.l d.q d.N} {x : (c.𝒜 k).X} {z : Fin (B.DA k) → Ql c.l} :
    z ∈ B.AutomorphicCharacterEigenPiece k t x ↔ (B.eQ k).map (groupRingCharacterToField c.E t) *ᵥ z = z ∧ B.automorphicCharacterCombination k t z ∈ (c.𝒜 k).V x := by
  rw [AutomorphicCharacterEigenPiece, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply, Module.End.one_apply,
    sub_eq_zero, Submodule.mem_comap]
lemma adj_V (k : c.κ) (t : DiamondGroup c.l d.q d.N) (x : (c.𝒜 k).X) {y : Matrix (Fin (B.DA k)) (Fin (B.DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)}
    (hy : y ∈ Algebra.adjoin (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range fun j => mat (B.bA k) (d.OpQ _ d.alg d.χA j))) :
    ∀ z, B.automorphicCharacterCombination k t z ∈ (c.𝒜 k).V x → B.automorphicCharacterCombination k t (y.map (groupRingCharacterToField c.E t) *ᵥ z) ∈ (c.𝒜 k).V x :=
  adjoin_stable (groupRingCharacterToField c.E t) _ (((c.𝒜 k).V x).comap (B.automorphicCharacterCombination k t)) (by
    rintro _ ⟨j, rfl⟩ z hz
    show B.automorphicCharacterCombination k t ((B.LatticeOperatorMatrix k j).map (groupRingCharacterToField c.E t) *ᵥ z) ∈ (c.𝒜 k).V x
    rw [B.cbt_latticeOperatorMatrix_mulVec k t j z]
    exact taylorWiles_operator_mem_constituent k t j x hz) hy
lemma e_idem (k : c.κ) (t : DiamondGroup c.l d.q d.N) :
    (B.eQ k).map (groupRingCharacterToField c.E t) * (B.eQ k).map (groupRingCharacterToField c.E t) = (B.eQ k).map (groupRingCharacterToField c.E t) := by
  rw [← Matrix.map_mul, (B.h2 k).2.2.1]
lemma e_range (k : c.κ) (t : DiamondGroup c.l d.q d.N) {z : Fin (B.DA k) → Ql c.l}
    (hz : z ∈ LinearMap.range (Matrix.toLin' ((B.CQ k).map (groupRingCharacterToField c.E t)))) :
    (B.eQ k).map (groupRingCharacterToField c.E t) *ᵥ z = z := by
  obtain ⟨u, rfl⟩ := hz
  rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul, B.e_C]
theorem top_pieces (k : c.κ) (t : DiamondGroup c.l d.q d.N) : ∃ s : Finset (c.𝒜 k).X,
    LinearMap.range (Matrix.toLin' ((B.CQ k).map (groupRingCharacterToField c.E t))) ≤ ⨆ x ∈ s, B.AutomorphicCharacterEigenPiece k t x := by
  have hfg : (d.AutomorphicBaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t)).FG := by
    rw [← B.range_cbt_eq_Sq, LinearMap.range_eq_map]
    exact (Module.Finite.fg_top (R := Ql c.l) (M := Fin (B.DA k) → Ql c.l)).map _
  have hS : d.AutomorphicBaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t) ≤ ⨆ x, (c.𝒜 k).V x ⊓ d.AutomorphicBaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t) := by
    rw [Sq_eq]
    exact (c.𝒜 k).span _ _ _ (d.q2_adm (groupRingCharacterToField c.E t))
  obtain ⟨s, hs⟩ := exists_finset_le _ hfg _ hS
  refine ⟨s, fun z hz => ?_⟩
  have hez := B.e_range k t hz
  have h1 : B.automorphicCharacterCombination k t z ∈ ⨆ x ∈ s, (c.𝒜 k).V x ⊓ d.AutomorphicBaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t) :=
    hs (by rw [← B.range_cbt_eq_Sq]; exact ⟨z, rfl⟩)
  rw [Submodule.mem_iSup_finset_iff_exists_sum] at h1
  obtain ⟨μ, hμ⟩ := h1
  have hz' : ∀ x, ∃ y, B.automorphicCharacterCombination k t y = μ x := fun x => by
    have h2 : (μ x : c.Γ → c.ι → Ql c.l) ∈ d.AutomorphicBaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t) := (μ x).2.2
    have h3 : (μ x : c.Γ → c.ι → Ql c.l) ∈ LinearMap.range (B.automorphicCharacterCombination k t) := by
      rw [B.range_cbt_eq_Sq]; exact h2
    exact h3
  choose y hy using hz'
  have e1 : z = ∑ x ∈ s, y x := B.cbt_injective k t (by rw [map_sum]; simp only [hy]; exact hμ.symm)
  have e2 : z = ∑ x ∈ s, (B.eQ k).map (groupRingCharacterToField c.E t) *ᵥ y x := by
    rw [← Matrix.mulVec_sum, ← e1, hez]
  rw [e2]
  refine Submodule.sum_mem _ fun x hx => ?_
  refine Submodule.mem_iSup_of_mem x (Submodule.mem_iSup_of_mem hx (B.mem_Pc_iff.2 ⟨?_, ?_⟩))
  · rw [Matrix.mulVec_mulVec, B.e_idem]
  · exact B.adj_V k t x (B.h2 k).2.2.2 _ (by rw [hy]; exact (μ x).2.1)
def sS (k : c.κ) (t : DiamondGroup c.l d.q d.N) : Finset (c.𝒜 k).X := Classical.choose (B.top_pieces k t)
def LatticeHeckePoints (k : c.κ) : Type :=
  {p : DiamondGroup c.l d.q d.N × (c.𝒜 k).X // p.2 ∈ B.sS k p.1 ∧ B.AutomorphicCharacterEigenPiece k p.1 p.2 ≠ ⊥}
instance (k : c.κ) : Finite (B.LatticeHeckePoints k) :=
  Finite.of_injective (β := Σ t : DiamondGroup c.l d.q d.N, {x // x ∈ B.sS k t})
    (fun p => ⟨p.1.1, ⟨p.1.2, p.2.1⟩⟩) (by
      rintro ⟨⟨t, x⟩, h⟩ ⟨⟨t', x'⟩, h'⟩ e
      simp only [Sigma.mk.injEq] at e
      obtain ⟨rfl, e⟩ := e
      have := eq_of_heq e
      simp only [Subtype.mk.injEq] at this
      subst this
      rfl)
end Lat
end
end LR.HeckeModuleSystems.TaylorWilesLattices
end
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.HeckeModuleSystems.TaylorWilesLattices
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
export _root_.TameTaylorWilesSystems (HasSameResidualTraces rc)
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (lift trace_generic_conj)
end LR.HeckeModuleSystems.TaylorWilesLattices
end
end AutomorphyLifting
namespace AutomorphyLifting
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.HeckeModuleSystems.TaylorWilesLattices
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
export _root_.TameTaylorWilesSystems (Pl)
end LR.HeckeModuleSystems.TaylorWilesLattices
end
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.HeckeModuleSystems.TaylorWilesLattices
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (pow_small)
end LR.HeckeModuleSystems.TaylorWilesLattices
end
end AutomorphyLifting
namespace AutomorphyLifting
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.FixedVectorLifting
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.ResidualLifting
export _root_.TameTaylorWilesSystems.ResidualLifting (admissible_update_iwahori)
noncomputable section
open _root_.TameTaylorWilesSystems.SphericalAtGoodPlaces hiding S_le_Iso' eig
open _root_.TameTaylorWilesSystems.FormsBaseChangeConditions hiding span_residue_basis_eq_algebraicForms
open _root_.TameTaylorWilesSystems.ReductionIsomorphism hiding red_iso scale
open _root_.TameTaylorWilesSystems.CommonEigenvector₂ hiding exists_common_eigenvector₃ u_ne
open _root_.TameTaylorWilesSystems.CongruenceKernel hiding int_eig
open _root_.TameTaylorWilesSystems.HeckeStability hiding T_stab U_comm U_stab inv_Q lift_eig rep_Q
open _root_.TameTaylorWilesSystems.TriangularCharpoly hiding beta_eq
open _root_.TameTaylorWilesSystems.ResidualOperators₂ hiding S_fd residualForms_le_iwahoriFixed S_lift sphericalHecke_comm_residualForms sphericalHecke_mem_residualForms iwahoriHecke_mem_residualForms inv_K rep_K
open _root_.TameTaylorWilesSystems.IwahoriCharacters _root_.AutomorphyLifting.LR.CongruenceIsotypicEigenvalues _root_.TameTaylorWilesSystems.CgF _root_.TameTaylorWilesSystems.IntegralTwistedLevel _root_.TameTaylorWilesSystems.ReducedTraces _root_.TameTaylorWilesSystems.IntegralEigenvalues₂ _root_.AutomorphyLifting.LR.CongruenceBaseChange _root_.TameTaylorWilesSystems.HeckeOperatorCongruence _root_.AutomorphyLifting.LR.CongruenceReductionIso _root_.AutomorphyLifting.LR.CongruenceEigenvectors _root_.AutomorphyLifting.LR.IntegralEigenvalues₃ _root_.AutomorphyLifting.LR.HeckeStableSubspaces _root_.AutomorphyLifting.LR.EigenvalueComparison _root_.TameTaylorWilesSystems.OneDimHeckeRatio _root_.AutomorphyLifting.LR.LevelFormsLifting
variable {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ}
  {Γ : Type} [Group Γ] {U : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι]
theorem ps_gen {l : ℕ} [Fact l.Prime] {E : Cf l} {Δ : Subgroup Γ} (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1)
    {τ : Γ → Matrix ι ι (OE E)} (𝒜 : Aut D Δ E τ) {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ}
    {χ : ∀ w : Pl L, Fin a → Fv w → Ql l} (hQ : Adm F T Q b χ) {w : Pl L} (hw : w ∈ Q) (hb : ∀ x, b w x < a)
    (hχ1 : ∀ w' ∈ Q, ∀ j y, Valued.v y = 1 → ‖χ w' j y - 1‖ < 1)
    (hq : (Ideal.absNorm w.asIdeal : kl l) = 1 ∨ a = 1) {ϖ : (Fv w)ˣ} (hϖ : Unif ϖ) (x : 𝒜.X) {P : Ideal Zb}
    (hP : Ov w P) {f : Γ → ι → Ql l} (hf0 : f ≠ 0) (hf1 : f ∈ 𝒜.V x)
    (hfS : f ∈ D.S Δ (fun g => (τ g).map ((↑) : OE E → Ql l)) Q b χ)
    {ft : Γ → ι → Ol l} {e : Ql l} (hft : pf (Ol l).subtype ft = e • f)
    (hb0 : pf (residue (Ol l)) ft ≠ 0) (Ls : Finset (Fin a)) (αb : kl l)
    (hnil : ∀ s ∈ Ls, ∃ M : ℕ, ((hkR (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 (diagonalPowerOnSet ϖ {s}) - αb • 1) ^ M)
      (pf (residue (Ol l)) ft) = 0)
    (hreg : ∀ j j', b w j ≠ b w j' → ∃ y, Valued.v y = 1 ∧ χ w ⟨b w j, hb j⟩ y ≠ χ w ⟨b w j', hb j'⟩ y)
    (hi : Irr (Gal L) (red (𝒜.r x))) :
    ∃ co : Fin (a + 1) → Ol l, (∀ j, residue (Ol l) (co j) ≠ 0) ∧
      (∀ s ∈ Ls, residue (Ol l) (co s.succ) / residue (Ol l) (co s.castSucc) = αb) ∧
      PSg w P (𝒜.r x) ϖ (fun j => χ w ⟨b w j, hb j⟩) fun j =>
        (Ideal.absNorm w.asIdeal : Ql l) ^ j.val * (co j.succ : Ql l) / (co j.castSucc : Ql l) := by
  have hA2 := admissible_update_iwahori hQ w hb
  have hS2 := forms_le_forms_update_iwahori D (Δ := Δ) (τ := fun g => (τ g).map ((↑) : OE E → Ql l)) hQ hw hb
  have hχ2 : ∀ v ∈ Q, ∀ j y, Valued.v y = 1 →
      ‖(Function.update χ w fun x => χ w ⟨b w x, hb x⟩) v j y - 1‖ < 1 := by
    intro v hv j y hy
    by_cases e : v = w
    · subst e
      rw [Function.update_self]
      exact hχ1 v hv _ y hy
    · rw [Function.update_of_ne e]
      exact hχ1 v hv j y hy
  have hft2 : pf (Ol l).subtype ft ∈ 𝒜.V x ⊓ D.S Δ (fun g => (τ g).map ((↑) : OE E → Ql l)) Q
      (Function.update b w fun x => x.val) (Function.update χ w fun x => χ w ⟨b w x, hb x⟩) := by
    rw [hft]
    exact Submodule.smul_mem _ _ ⟨hf1, hS2 hfS⟩
  obtain ⟨f2, co, hf2, hf20, hco, hrat⟩ := lift_fix D hFm hH1 𝒜 hA2 hw (Function.update_self _ _ _)
    hχ2 hq hϖ x hft2 hb0 Ls αb hnil
  have h1 := (HeckeStableSubspaces.rep_Q D 𝒜).1
  have hinvQ := HeckeStableSubspaces.inv_Q D 𝒜
  have hI1 := HeckeOperatorCongruence.S_le_Iso_at D h1 hinvQ hQ hw hfS
  have hI2 := HeckeOperatorCongruence.S_le_Iso_at D h1 hinvQ hA2 hw hf2.2
  rw [Function.update_self, Function.update_self] at hI2
  simp only [Function.update_self] at hco
  let u : ℕ → Ql l := fun j => if h : j < a + 1 then (co ⟨j, h⟩ : Ql l) else 1
  have hu : ∀ j (h : j < a + 1), u j = co ⟨j, h⟩ := fun j h => dif_pos h
  have hco0 : ∀ i, (co i : Ql l) ≠ 0 := fun i h => (hco i).1 (by
    have : co i = 0 := Subtype.ext h
    rw [this, map_zero])
  have hps := 𝒜.ps x w P ϖ (b w) hb (χ w) u hi (hQ.1 w hw).1 hP hϖ (hQ.1 w hw).2.1 (hQ.1 w hw).2.2.2 hreg
    ((Submodule.ne_bot_iff _).2 ⟨f, ⟨hf1, hI1⟩, hf0⟩) f2 ⟨hf2.1, hI2⟩ hf20 (fun j hj => by
      have hj' : j < a + 1 := by omega
      rw [hu j hj']
      exact ⟨hco0 _, (hco ⟨j, hj'⟩).2⟩)
  refine ⟨co, fun j => (hco j).1, hrat, ?_⟩
  convert hps using 2
  rename_i j
  have e1 : u (j.val + 1) = co j.succ := hu _ (by omega)
  have e2 : u j.val = co j.castSucc := hu _ (by omega)
  rw [e1, e2]
end
end LR.FixedVectorLifting
end
end AutomorphyLifting
namespace AutomorphyLifting
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.FixedVectorLifting
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.ResidualLifting
export _root_.TameTaylorWilesSystems (rc)
end LR.FixedVectorLifting
end
end AutomorphyLifting
namespace AutomorphyLifting
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.HeckeModuleSystems
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (changeCoeff_injective)
end LR.HeckeModuleSystems
end
end AutomorphyLifting
