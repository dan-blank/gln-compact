import Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.GaloisCompatibility
import Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.ArtinCharacters
import Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.RamanujanSelberg
import Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
section
open scoped Matrix Classical Pointwise NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData NumberField WeilDeligneTheory
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.ArtinLocalParameters₂
variable {F K : TotallyRealSubfield} {R : WeilDeligneTheory.Rest} {n n' : ℕ}
def IsTrivialOnGaloisGroup (ρ : GG F →* WeilDeligneTheory.Mat n ℂ) (M : Fld) : Prop := ∀ g : GG F, g.1 ∈ CharactersWithLocalConditions.Gal M → ρ g = 1
lemma Z_fam {ρ : GG F →* WeilDeligneTheory.Mat n ℂ} {M : Fld} (hM : FiniteDimensional ℚ M) (h : IsTrivialOnGaloisGroup ρ M) (v : TotallyRealFieldFinitePlace F) (t) {g}
    (hg : g ∈ (pt F v).W) : Z (pt F v) (artinLocalParameters F (ch ρ) (.inl v)) t g = ch ρ g := by
  have hW := weil
  let ψ : (pt F v).W →* WeilDeligneTheory.Mat n ℂ := ρ.comp (Subgroup.inclusion fun g hg => ((hW.le _).2 hg).2)
  have : IsSmoothCharacterBounded False (pt F v).k (pt F v).P n (restrictConjCharacter (pt F v).W 1 (ch ρ)) :=
    ⟨ψ, ⟨M, hM, fun g _ hg => h ⟨g, _⟩ hg⟩, False.elim, by
      unfold restrictConjCharacter ch; congr 1; funext g
      rw [inv_one, one_mul, mul_one]; exact subgroupExtendByZero_of_mem₂ _ ((hW.le _).2 g.2).2⟩
  rw [artinLocalParameters, invariant_parameterOfCharacter hW _ this, restrictConjCharacter_of_mem hg, inv_one, one_mul, mul_one]
lemma character_one_eq_dim₂ (ρ : GG F →* WeilDeligneTheory.Mat n ℂ) : ch ρ 1 = n :=
  (subgroupExtendByZero_coe _ (1 : GG F)).trans (by simp)
def cj (F : TotallyRealSubfield) (v : TotallyRealFieldInfinitePlace F) : GG F :=
  ⟨_, conjAt_mem (F.tr.isReal v) (Classical.epsilon_spec (exists_conjAt F.K v))⟩
lemma isConjAt_chosen_conjugation (v : TotallyRealFieldInfinitePlace F) : IsConjAt F.K v (cj F v) := Classical.epsilon_spec (exists_conjAt F.K v)
lemma mem_galoisGroup_of_isConjAt {v : TotallyRealFieldInfinitePlace F} {c : G} (h : IsConjAt F.K v c) (L : TotallyRealSubfield) : c ∈ GG L := by
  obtain ⟨φ, -, h⟩ := h
  have := conj_mem h L 1
  rwa [inv_one, one_mul, mul_one] at this
lemma fam_real (ρ : GG F →* WeilDeligneTheory.Mat n ℂ) (v : TotallyRealFieldInfinitePlace F) (e : Bool) (h : ρ (cj F v) = ((-1 : ℂ) ^ e.toNat) • 1) :
    artinLocalParameters F (ch ρ) (.inr v) = Multiset.replicate n (.inl (e, 0), 0) := by
  have e2 : ch ρ (Classical.epsilon (IsConjAt F.K v)) = (-1 : ℂ) ^ e.toNat * n :=
    (subgroupExtendByZero_coe _ (cj F v)).trans (by rw [h]; simp)
  rw [artinLocalParameters, character_one_eq_dim₂, e2]
  cases e <;> simp
lemma fam_even {ρ : GG F →* WeilDeligneTheory.Mat n ℂ} {L : TotallyRealSubfield} (h : IsTrivialOnGaloisGroup ρ L.K) (v : TotallyRealFieldInfinitePlace F) :
    artinLocalParameters F (ch ρ) (.inr v) = Multiset.replicate n (.inl (false, 0), 0) :=
  fam_real ρ v false (by simpa using h _ (mem_galoisGroup_of_isConjAt (isConjAt_chosen_conjugation v) L))
lemma tensor_replicate_parameter (a b : ℕ) (e e' : Bool) : tenP (l := locR) (Multiset.replicate a (.inl (e, 0), 0))
    (Multiset.replicate b (.inl (e', 0), 0)) = Multiset.replicate (a * b) (.inl (xor e e', 0), 0) := by
  rw [← Multiset.nsmul_singleton, ← Multiset.nsmul_singleton, ← Multiset.nsmul_singleton, tensorParameter_nsmul,
    laws_real.tensorComm₂, tensorParameter_nsmul, smul_smul, mul_comm]
  congr 1
  simp [tenP, locR, RI.realWeilTensorDecomposition, Bool.xor_comm]

lemma artin {L : TotallyRealSubfield} {ρ : GG F →* WeilDeligneTheory.Mat n ℂ} (hρ : IsTrivialOnGaloisGroup ρ L.K) (I : Type) [Fintype I] (m : I → ℤ) (E : I → TotallyRealSubfield)
    (h : ∀ i, F ≤ E i) (χ : ∀ i, GG (E i) →* ℂˣ) (hχ : ∀ i, TrivOn (χ i) L)
    (e : ∀ g : GG F, ∑ i, (m i : ℂ) * indChar _ (chiOf (h i) (χ i)) g = (ρ g).trace) (v) :
    (show ((WeilDeligneTheory.world R).loc F v).Par from artinLocalParameters F (ch ρ) v) + ∑ i, (-m i).toNat • InduceFamily (W := WeilDeligneTheory.world R) (h i) (artinLocalParameters (E i) (characterExtendByZero₃ (χ i))) v
      = ∑ i, (m i).toNat • InduceFamily (W := WeilDeligneTheory.world R) (h i) (artinLocalParameters (E i) (characterExtendByZero₃ (χ i))) v := by
  have hW := weil
  rcases v with v | v
  · refine Z_inj hW (pt F v) (funext fun t => funext fun g => ?_)
    by_cases hg : g ∈ (pt F v).W
    · have := int_sum m _ _ (e ⟨g, ((hW.le _).2 hg).2⟩)
      simp only [← Z_ind_chi (R := R) hW _ (hχ _) t v hg] at this
      rw [map_add, map_sum, map_sum]
      simp only [map_nsmul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
      rw [← this]; congr 1
      exact (Z_fam L.fd hρ v t hg).trans (subgroupExtendByZero_of_mem₂ _ _)
    · rw [Z_not _ _ _ hg, Z_not _ _ _ hg]
  · obtain ⟨φ, -⟩ := exists_ext F.K v.embedding
    obtain ⟨c, hc⟩ := exists_conj φ
    obtain ⟨g, rfl⟩ := exists_infinitePlace_eq φ v
    choose p p1 p2 using fun i => ind_chi_real (R := R) (h i) hc (χ i) g
    have e1 := e 1
    have e2 := e ⟨_, conj_mem hc F g⟩
    rw [map_one] at e1
    rw [hρ _ (conj_mem hc L g)] at e2
    have : (n, 0) + ∑ i, (-m i).toNat • p i = ∑ i, (m i).toNat • p i := sumDiffHom_injective (by
      simp only [map_add, map_sum, map_nsmul, p2]
      ext
      · simpa [Prod.fst_sum, SumDiffHom] using int_sum m _ _ e1
      · simpa [Prod.snd_sum, SumDiffHom] using int_sum m _ _ e2)
    have := congrArg RealParameterOfMultiplicities this
    simp only [map_add, map_sum, map_nsmul] at this
    simp only [p1]
    rw [fam_even hρ]
    simpa [RealParameterOfMultiplicities] using this

lemma tensor_character_artinParameter {L : TotallyRealSubfield} {M : Fld} (hM : FiniteDimensional ℚ M) {ρ : GG F →* WeilDeligneTheory.Mat n ℂ} (hρ : IsTrivialOnGaloisGroup ρ L.K)
    {η : GG F →* ℂˣ} (hη : ∀ g : GG F, g.1 ∈ CharactersWithLocalConditions.Gal M → η g = 1) :
    tensorFamily₂ (W := WeilDeligneTheory.world R) (artinLocalParameters F (ch ρ)) (artinLocalParameters F (characterExtendByZero₃ η)) = artinLocalParameters F (ch (twR ((Units.coeHom ℂ).comp η) ρ)) := by
  have hW := weil
  have e1 : characterExtendByZero₃ η = ch (twR ((Units.coeHom ℂ).comp η) (1 : GG F →* WeilDeligneTheory.Mat 1 ℂ)) := by
    unfold characterExtendByZero₃ ch; congr 1; funext g; simp [twistRep_apply₅]
  obtain ⟨N, hN, -, l1, l2⟩ := exists_normal_gal_le_gal L.fd hM
  funext v
  rw [e1]
  rcases v with v | v
  · refine Z_inj hW (pt F v) (funext fun t => funext fun g => ?_)
    by_cases hg : g ∈ (pt F v).W
    · have m := ((hW.le _).2 hg).2
      refine (z_tenP hW _ _ _ t g).trans ?_
      rw [Z_fam L.fd hρ v t hg, Z_fam hM (fun g b => by simp [twistRep_apply₅, hη g b]) v t hg,
        Z_fam hN (fun g b => by simp [twistRep_apply₅, hη g (l2 b), hρ g (l1 b)]) v t hg,
        ch, ch, ch, subgroupExtendByZero_of_mem₂ _ m, subgroupExtendByZero_of_mem₂ _ m, subgroupExtendByZero_of_mem₂ _ m]
      simp [twistRep_apply₅, mul_comm]
    · rw [Z_not _ _ _ hg, Z_not _ _ _ hg]
  · obtain ⟨e, he⟩ : ∃ e : Bool, (η (cj F v) : ℂ) = (-1) ^ e.toNat := by
      rcases mul_self_eq_one_iff.1 (show (η (cj F v) : ℂ) * η (cj F v) = 1 by
        rw [← Units.val_mul, ← map_mul, show cj F v * cj F v = 1 from Subtype.ext (WeilDeligneTheory.F.conj_sq (isConjAt_chosen_conjugation v))]
        simp) with q | q
      exacts [⟨false, by simpa using q⟩, ⟨true, by simpa using q⟩]
    rw [tensorFamily₂, fam_even hρ, fam_real _ v e (by simp [twistRep_apply₅, he]),
      fam_real _ v e (by simp [twistRep_apply₅, he, hρ _ (mem_galoisGroup_of_isConjAt (isConjAt_chosen_conjugation v) L)])]
    simpa using tensor_replicate_parameter n 1 false e
end AutomorphicRepresentationsGL.ArtinLocalParameters₂
end
end
section
open scoped Matrix Classical Pointwise NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData NumberField WeilDeligneTheory Filter
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.ArtinLocalParameters₂
variable {F K : TotallyRealSubfield} {R : WeilDeligneTheory.Rest} {n : ℕ}

theorem brauerG {L : TotallyRealSubfield} (hg : SymmetricPowerDeduction.Gal F L) {ρ : GG F →* WeilDeligneTheory.Mat n ℂ} (hρ : IsTrivialOnGaloisGroup ρ L.K) :
    ∃ (I : Type) (_ : Fintype I) (m : I → ℤ) (E : I → TotallyRealSubfield) (h : ∀ i, F ≤ E i) (χ : ∀ i, GG (E i) →* ℂˣ),
    (∀ i, SymmetricPowerDeduction.Gal (E i) L ∧ TrivOn (χ i) L) ∧
    (∀ g : GG F, ∑ i, (m i : ℂ) * indChar _ (chiOf (h i) (χ i)) g = (ρ g).trace) ∧
    ∃ (T : Type) (_ : Fintype T) (r : T → GG F), Reps ⊤ ((GG L).subgroupOf (GG F)) r ∧
      ((∑ i, m i * (if χ i = 1 then 1 else 0) : ℤ) : ℂ) * Fintype.card T = ∑ t, (ρ (r t)).trace := by
  let N := (GG L).subgroupOf (GG F)
  have : N.Normal := ⟨fun n hn g => hg.2 g g.2 n hn⟩
  have : CompactSpace (GG F) :=
    isCompact_iff_compactSpace.1 ((GG F).isClosed_of_isOpen (GlobalParameters₂.isOpen_absoluteGaloisSubgroup F)).isCompact
  have : Finite (GG F ⧸ N) :=
    N.quotient_finite_of_isOpen ((GlobalParameters₂.isOpen_absoluteGaloisSubgroup L).preimage continuous_subtype_val)
  let ρ' : GG F ⧸ N →* WeilDeligneTheory.Mat n ℂ := QuotientGroup.lift N ρ fun g hg => hρ g hg
  obtain ⟨I, hI, m, H, χ, hsum⟩ := WeilDeligneTheory.brauer (GG F ⧸ N) n ρ'
  let π := QuotientGroup.mk' N
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
  have k1 : ∀ g : GG F, g.1 ∈ GG L ↔ π g = 1 := fun g => (QuotientGroup.eq_one_iff (N := N) g).symm
  have ex : ∀ i, ∃ E : TotallyRealSubfield, E ≤ L ∧ GG E = ((H i).comap π).map (GG F).subtype := fun i =>
    GlobalParameters₂.exists_fixed L _ fun g hg' => ⟨⟨g, GG_antitone hg.1 hg'⟩, by
      change π _ ∈ H i
      rw [(k1 _).1 hg']; exact one_mem _, rfl⟩
  choose E hE eE using ex
  have le : ∀ i, GG (E i) ≤ GG F := fun i => eE i ▸ Subgroup.map_subtype_le _
  have mem : ∀ i (g : GG F), g.1 ∈ GG (E i) ↔ π g ∈ H i := fun i g => by
    rw [eE]; simp
  let p : ∀ i, GG (E i) →* H i := fun i =>
    (π.comp (Subgroup.inclusion (le i))).codRestrict _ fun g => (mem i _).1 g.2
  have ps : ∀ i, Function.Surjective (p i) := fun i y => by
    obtain ⟨g, e⟩ := hπ y
    exact ⟨⟨g, (mem i g).2 (e ▸ y.2)⟩, Subtype.ext e⟩
  have pk : ∀ i (g : GG (E i)), g.1 ∈ GG L ↔ p i g = 1 := fun i g =>
    (k1 ⟨g, le i g.2⟩).trans ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
  have fin := Fintype.ofFinite (GG F ⧸ N)
  refine ⟨I, hI, m, E, fun i => GlobalParameters₂.le_of_absoluteGaloisSubgroup_le (le i), fun i => (χ i).comp (p i), fun i =>
    ⟨⟨hE i, fun g h => hg.2 g (le i h)⟩, fun g h => by simp [(pk i g).1 h]⟩, fun g => ?_,
    GG F ⧸ N, fin, Quotient.out, ⟨fun _ => trivial, fun s _ => ⟨s, QuotientGroup.eq.1 (Quotient.out_eq _)⟩,
      fun a b e => by rw [← a.out_eq', ← b.out_eq']; exact QuotientGroup.eq.2 e⟩, ?_⟩
  · refine Eq.trans ?_ (hsum (π g))
    exact Finset.sum_congr rfl fun i _ => congrArg _
      (GlobalParameters₂.indChar_comap π hπ (H i) _ (mem i) (χ i) _ (fun _ _ => rfl) g)
  · have h1 := Finset.sum_congr (s₁ := Finset.univ) rfl fun g _ => hsum g
    rw [Finset.sum_comm] at h1
    simp only [← Finset.mul_sum, GlobalParameters₂.sum_indChar] at h1
    have iff : ∀ i, (χ i).comp (p i) = 1 ↔ χ i = 1 := fun i =>
      ⟨fun e => (MonoidHom.cancel_right (ps i)).1 (e.trans (MonoidHom.one_comp _).symm),
        fun e => by rw [e, MonoidHom.one_comp]⟩
    rw [Int.cast_sum, Finset.sum_mul]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h1.trans (Finset.sum_congr rfl fun γ _ => ?_))
    · by_cases e : χ i = 1
      · rw [if_pos e, if_pos ((iff i).2 e)]; simp
      · rw [if_neg e, if_neg (mt (iff i).1 e)]; simp
    · conv_lhs => rw [← γ.out_eq']
      rfl

end AutomorphicRepresentationsGL.ArtinLocalParameters₂
end
end
