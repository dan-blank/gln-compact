import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.SolubleStatement
import Functoriality.SmallRank.GaloisRepresentations.Automorphy.AutomorphicInduction
import Functoriality.SmallRank.AutomorphicForms.ArthurClozel.StrongLifting
import Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.CMCharacters
import Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.GaloisCharacters
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {n l : ℕ} [Fact l.Prime]
def IsCyclicPrimeDegreeExtension (d : ℕ) (k k' : Fld) : Prop := d.Prime ∧ k ≤ k' ∧ ∃ (ξ : G → Multiplicative (ZMod d)) (s : G),
  IsHom (Gal k) ξ ∧ (∀ g ∈ Gal k, ξ g = 1 ↔ g ∈ Gal k') ∧ s ∈ Gal k ∧ ξ s = Multiplicative.ofAdd 1
theorem ex_zmod {Γ : Type} [Group Γ] [Finite Γ] [Nontrivial Γ] [Group.IsSolvable Γ] :
    ∃ (d : ℕ) (f : Γ →* Multiplicative (ZMod d)) (s : Γ), d.Prime ∧ f s = Multiplicative.ofAdd 1 := by
  have : Nontrivial (Abelianization Γ) :=
    QuotientGroup.nontrivial_iff.2 (Group.IsSolvable.commutator_lt_top_of_nontrivial Γ).ne
  obtain ⟨I, _, m, h1, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite (Abelianization Γ)
  obtain ⟨i⟩ : Nonempty I := by
    by_contra h
    have := not_nonempty_iff.1 h
    exact not_subsingleton _ e.toEquiv.subsingleton
  obtain ⟨s, hs⟩ := QuotientGroup.mk_surjective (e.symm fun _ => Multiplicative.ofAdd 1)
  refine ⟨(m i).minFac, (AddMonoidHom.toMultiplicative (ZMod.castHom (m i).minFac_dvd _).toAddMonoidHom).comp
    ((Pi.evalMonoidHom _ i).comp (e.toMonoidHom.comp Abelianization.of)), s, Nat.minFac_prime (h1 i).ne', ?_⟩
  have : e (Abelianization.of s) = fun _ => Multiplicative.ofAdd 1 := (congrArg e hs).trans (e.apply_symm_apply _)
  simp [this, ZMod.cast_one (m i).minFac_dvd]
theorem IsCyclicPrimeDegreeExtension.sup {d F F' E₀} (K : GaloisRepresentationFacts) (h : IsCyclicPrimeDegreeExtension d F F') (t : TR F') (hE : ImaginaryQuadratic E₀) : IsCyclicPrimeDegreeExtension d (F ⊔ E₀) (F' ⊔ E₀) := by
  obtain ⟨hd, le, ξ, s, h1, h2, h3, h4⟩ := h
  obtain ⟨-, -, -, cx, ⟨c, hc⟩, -⟩ := K.cmf F' E₀ t hE
  obtain ⟨-, -, -, -, -, tw, -⟩ := K.cmf F E₀ (t.of_le le) hE
  have c1 := gal_anti le (cx c hc).1
  obtain ⟨s', a, b⟩ : ∃ s' ∈ Gal (F ⊔ E₀), ξ s' = Multiplicative.ofAdd 1 := by
    by_cases e : s ∈ Gal E₀
    · exact ⟨s, mem_Gal_sup.2 ⟨h3, e⟩, h4⟩
    · exact ⟨s * c, mem_Gal_sup.2 ⟨mul_mem h3 c1, tw s h3 c c1 e (cx c hc).2.1⟩, by
        rw [h1 _ h3 _ c1, (h2 c c1).2 (cx c hc).1, mul_one, h4]⟩
  exact ⟨hd, sup_le_sup_right le _, ξ, s', h1.mono Gal_sup_le_left, fun g hg => by
    rw [h2 g (Gal_sup_le_left hg), mem_Gal_sup, and_iff_left (Gal_sup_le_right hg)], a, b⟩
theorem tw_of_res (hn : 0 < n) {k k' : Fld} (ι : Ql l ≃+* ℂ) (go : GalOver k k') {R r : Rep n (Ql l)}
    (hR : IsHom (Gal k) R) (hr : IsHom (Gal k) r) (i : Irr (Gal k') R) (Y : GL (Fin n) (Ql l))
    (e : ∀ g ∈ Gal k', r g = Y * R g * Y⁻¹) : ∃ χ : Gal k →* ℂˣ, (∀ g : Gal k, (g : G) ∈ Gal k' → χ g = 1) ∧
      ∀ g ∈ Gal k, r g = Y * twF ι R χ g * Y⁻¹ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have key : ∀ s : Gal k, ∃ a : Ql l, (Y⁻¹ * r s * Y * (R s)⁻¹).val = a • 1 := fun ⟨s, hs⟩ =>
    i.schur hn _ fun g hg => by
      have g' := gal_anti go.1 hg
      have h1 := e _ ((WeilDeligneTheory.GalOver.conj_iff go hs).2 hg)
      rw [hr _ (mul_mem (inv_mem hs) g') _ hs, hr _ (inv_mem hs) _ g', hr.inv hs,
        hR _ (mul_mem (inv_mem hs) g') _ hs, hR _ (inv_mem hs) _ g', hR.inv hs, e g hg] at h1
      rw [← Units.val_mul, ← Units.val_mul]; congr 1
      calc _ = Y⁻¹ * r s * (Y * ((R s)⁻¹ * R g * R s) * Y⁻¹) * Y * (R s)⁻¹ := by group
        _ = _ := by rw [← h1]; group
  choose a ha using key
  have v : ∀ s : Gal k, (Y⁻¹ * r s * Y).val = a s • (R s).val := fun s => by
    rw [← inv_mul_cancel_right (Y⁻¹ * r s * Y) (R s), Units.val_mul, ha, Matrix.smul_mul, Matrix.one_mul]
  have inj : ∀ (s : GL (Fin n) (Ql l)) (b c : Ql l), b • s.val = c • s.val → b = c := fun s b c h =>
    smul_left_injective _ s.ne_zero h
  have one : ∀ s : Gal k, (s : G) ∈ Gal k' → a s = 1 := fun s hs => inj (R s) _ _ (by
    rw [← v, e _ hs, one_smul]; congr 1; group)
  let f : Gal k →* ℂ := ι.toMonoidHom.comp ⟨⟨a, one 1 (one_mem _)⟩, fun s t => inj (R (s * t : Gal k)) _ _ (by
    show a _ • _ = (a s * a t) • _
    rw [← v, Subgroup.coe_mul, hR _ s.2 _ t.2, hr _ s.2 _ t.2, Units.val_mul (R s), ← smul_mul_smul_comm, ← v, ← v,
      ← Units.val_mul]; congr 1; group)⟩
  refine ⟨f.toHomUnits, fun g hg => Units.ext (by simp [f, one g hg]), fun g hg => ?_⟩
  rw [show twF ι R f.toHomUnits g = Y⁻¹ * r g * Y from Units.ext (by
    rw [characterTwist_val _ _ _ hg, v ⟨g, hg⟩]; simp [f])]
  group
end AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {n l : ℕ} [Fact l.Prime]
def Gd (π : FC n) : Prop := π.Pol ∨ ∃ e, π.RegularAlgebraicEssSelfDual e
def AutW (k : Fld) (ι : Ql l ≃+* ℂ) (R : Rep n (Ql l)) : Prop :=
  ∃ π : FC n, π.k = k ∧ π.π.IsRegularAlgebraic ∧ HasFr k ι R π.sat
theorem AutW.elim {k : Fld} [NumberField k] {ι : Ql l ≃+* ℂ} {R : Rep n (Ql l)} (h : AutW k ι R) :
    ∃ π : Cusp k (Fin n), π.IsRegularAlgebraic ∧ HasFr k ι R (FC.sat ⟨k, inferInstance, π⟩) := by
  obtain ⟨⟨_, _, π⟩, rfl, h⟩ := h; exact ⟨π, h⟩
section
variable {F : Type} [Field F] [NumberField F]
theorem tw_tw (π : Cusp F (Fin n)) (a b : Hecke F) : (π.tw a).tw b = π.tw (a.mul b) := Subtype.ext (by
  rw [Cusp.tw_val, Cusp.tw_val, Cusp.tw_val, ← Submodule.map_comp]
  congr 1; ext f g; simp [mulFn, Hecke.mul]; ring)
theorem tw_one (π : Cusp F (Fin n)) {a : Hecke F} (h : ∀ x, a.χ x = 1) : π.tw a = π := Subtype.ext (by
  rw [Cusp.tw_val]
  exact (congrArg (fun f => Submodule.map f _) (LinearMap.ext fun f => funext fun g => by simp [mulFn, h])).trans
    (Submodule.map_id _))
theorem tw_iter (π : Cusp F (Fin n)) (η : Hecke F) (i : ℕ) : (fun π => π.tw η)^[i] π = π.tw (η.pow i) := by
  induction i with
  | zero => exact (tw_one π fun x => by simp [Hecke.pow]).symm
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, tw_tw]
    congr 1; exact Hecke.ext' fun x => by simp [Hecke.pow, Hecke.mul, zpow_add_one₀]
end
theorem isArtinCharacter_zpow {k N : Fld} [NumberField k] {χ : Gal k →* ℂˣ} {η : Hecke k} (fN : FiniteDimensional ℚ N)
    (h : ∀ g : Gal k, (g : G) ∈ Gal N → χ g = 1) (a : IsArt χ η) (i : ℤ) : IsArt (χ ^ i) (η.pow i) := fun x => by
  obtain ⟨g, e⟩ := F.toAb_surj (globalArtinMap₂ k x)
  show η.χ x ^ i = _
  rw [a, F.hecke_spec (cont_fin fN h) x g e, F.hecke_spec (cont_fin fN fun g hg => by simp [h g hg]) x g e]; simp
variable (X : SolubleAutomorphy)
include X
theorem fr_tw {k N : Fld} [NumberField k] (fN : FiniteDimensional ℚ N) {ι : Ql l ≃+* ℂ} {R : Rep n (Ql l)}
    {χ : Gal k →* ℂˣ} {η} (h : ∀ g : Gal k, (g : G) ∈ Gal N → χ g = 1) (a : IsArt χ η) (hR : IsRepQ (Gal k) R)
    {π : Cusp k (Fin n)} (f : HasFr k ι R (FC.sat ⟨k, inferInstance, π⟩)) :
    HasFr k ι (twF ι R χ) (FC.sat ⟨k, inferInstance, π.tw η⟩) :=
  (characterTwist_spec fN ι h hR).2.2.2 _ _ f ((X.K.satOps n k inferInstance π).2.2.2.1 χ η N fN h a)
end AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {n l : ℕ} [Fact l.Prime]
section
variable {K : Type} [Field K] [NumberField K]
def hcj (κ : Hecke K) (σ : K ≃+* K) : Hecke K :=
  ⟨κ.χ.comp (ideleConjHom σ), κ.cont.comp (continuous_ideleConj σ), fun a => (congrArg κ.χ (ideleConj_principal σ a)).trans (κ.triv _)⟩
theorem heckeConj_apply (κ : Hecke K) (σ : K ≃+* K) (x) : (hcj κ σ).χ x = κ.χ (cjI σ x) := rfl
theorem cusp_conj_twist (π : Cusp K (Fin n)) (σ : K ≃+* K) (κ : Hecke K) : (π.tw κ).cj σ = (π.cj σ).tw (hcj κ σ) := Subtype.ext (by
  rw [ArthurClozelStrongLifting.cusp_conj_val, Cusp.tw_val, Cusp.tw_val, ArthurClozelStrongLifting.cusp_conj_val, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1; ext f g; simp [mulFn, LinearMap.funLeft_apply, adelicDet_adelicTransport, heckeConj_apply])
theorem isCentralCharacter_conj {π : Cusp K (Fin n)} {ω} (h : π.IsCC ω) (σ : K ≃+* K) : (π.cj σ).IsCC (hcj ω σ) := fun φ hφ z g => by
  rw [ArthurClozelStrongLifting.cusp_conj_val] at hφ
  obtain ⟨ψ, hψ, rfl⟩ := hφ
  simp [LinearMap.funLeft_apply, adelicTransport_mul, adelicTransport_adelicScalar, h ψ hψ, heckeConj_apply]
end
theorem exists_artinCharacter_of_finite_order (W : WeilGroupTheorems) {k : Fld} [NumberField k] (κ : Hecke k) {r : ℕ} (r0 : 0 < r) (h : ∀ x, κ.χ x ^ r = 1) :
    ∃ (χ : Gal k →* ℂˣ) (N : Fld), FiniteDimensional ℚ N ∧ (∀ g : Gal k, (g : G) ∈ Gal N → χ g = 1) ∧ IsArt χ κ := by
  have : NeZero r := ⟨r0.ne'⟩
  have fin : (κ.χ.range : Set ℂˣ).Finite :=
    (show Set.Finite (rootsOfUnity r ℂ : Set ℂˣ) from inferInstanceAs (Finite (rootsOfUnity r ℂ))).subset (by rintro _ ⟨x, rfl⟩; exact h x)
  have : Finite κ.χ.range := fin
  obtain ⟨χ, N, a, b, c⟩ := W.hecke.surj k ℂˣ κ.χ (by
    have := ((fin.subset (Set.sdiff_subset (t := {1}))).isClosed.preimage κ.cont).isOpen_compl
    convert this using 1
    ext x; simp) (Subgroup.finiteIndex_ker _) κ.triv
  exact ⟨χ, N, a, b, fun x => by rw [c]⟩
end AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {n l : ℕ} [Fact l.Prime]
variable (X : SolubleAutomorphy)
include X
omit X in
theorem complexConj_mem_gal_of_totallyReal₃ {F : Fld} (hF : TR F) {c} (hc : IsCx c) : c ∈ Gal F ∧ c * c = 1 := by
  obtain ⟨φ, h⟩ := hc
  have := hF.2
  exact ⟨mem_Gal.2 fun x hx => φ.injective ((h x).trans (RingHom.congr_fun (InfinitePlace.isReal_mk_iff.1
    (IsTotallyReal.isReal (.mk (φ.comp (algebraMap F Qb))))) ⟨x, hx⟩)), by ext z; exact φ.injective (by simp [h])⟩
omit X in
theorem tr_self {k : Fld} {c} (hc : c ∈ Gal k) : GaloisRepresentationBasics.Tr c k k := fun g => by
  rw [mul_mem_cancel_right (inv_mem hc), mul_mem_cancel_left hc]
omit X in
theorem exists_isComplexConjugation₃ : ∃ c, IsCx c :=
  (exists_complexConj_of_embedding (IsAlgClosed.lift (R := ℚ) (S := Qb) (M := ℂ)).toRingHom).imp fun _ h => ⟨_, h⟩
end AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers
end
end
