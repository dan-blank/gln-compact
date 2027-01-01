import GaussianModel.Ramanujan.AutomorphicInduction.SymmetricSquare
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.InducedCharacters
import AutomorphicForms.GeneralLinear.NumberFields.Parts.Glue
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.DirichletMeans
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.BesselInequality
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.WeakTraceLimits
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.RootPowerSums
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.InducedTrivialCharacter
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Patching
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.GaloisAscent
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.RepresentedSums
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.RankinSelbergResidues
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.EigenformParameters
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Preliminaries
import GaussianModel.Ramanujan.Automorphic.QuadraticExtension
-- Rank two from rank three and up, inside `Descent.core`: the translation between the two notions of automorphic family, and `core` with the kernel in place of `represents_low`.
-- `Descent.Core` is stated as before; the new inputs are the transfers and the moved characters.
section
open NumberField Filter Topology Complex RamanujanSelberg Automorphic Automorphic.Primes FormsAsCovers.Close
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.Descent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link
/-- `s_geo` in rank 3 and up only: nothing about rank two enters -/
theorem represents_high (R : St_rankin) {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L) (hE : LanglandsGroupTheory.Equipped L)
    {k : Type} [Field k] [NumberField k]
    (H : ∀ α : Sys k, LanglandsGroupTheory.Represents Θ α → ∃ (S : Finset (Pl k)) (r : ℕ) (c : Fin r → Sys k), (∀ i, IsUnimodularCuspidalOff S (c i) ∧ LanglandsGroupTheory.Represents Θ (c i)) ∧ ∀ v ∉ S, α v = ∑ i, c i v)
    {n : ℕ} (hn : 2 < n) (f : FormsOfAllRanks.Statement.Eigenform n k) (G : FormsAsCovers.Close.Geometry f) : LanglandsGroupTheory.Represents Θ (FormsAsCovers.Statement.params f) := by
  by_contra na
  obtain ⟨g, hg⟩ := (s_eig k).2 n (by omega) (ofReleaseK f)
  have ha : IsUnimodularCuspidalOff f.S (FormsAsCovers.Statement.params f) := ⟨⟨g, hg⟩, fun v hv => unr k g v _ (hg v hv)⟩
  have hb : IsUnimodularCuspidalOff f.S (cj (FormsAsCovers.Statement.params f)) := ⟨(Main.Top.s_RankinSelbergIntegrals_satakeTheoryBasicProperties k).cj _ _ ha.1, fun v hv z hz => by
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
    exact (RCLike.norm_conj _).trans (ha.2 v hv w hw)⟩
  have bA := (auxiliary_assembly_step_holds k).tm _ ha.tm
  have e (v) : tr (cj (FormsAsCovers.Statement.params f)) v = conj (tr (FormsAsCovers.Statement.params f) v) := (map_multiset_sum conj _).symm
  obtain ⟨r1, r2⟩ := R k _ _ _ ha hb
  refine G L Θ hE (fun L' _ _ Θ' s => ?_) (Geo.persists (A := tr (FormsAsCovers.Statement.params f)) bA r1 (r2.imp (fun h => by simpa only [e] using h) fun ⟨t, h⟩ =>
    ⟨t, (ev_notMem f.S).mono fun v hv => ?_⟩))
  · have u := Geo.uncorrelated (Θ := Θ') bA fun α h => let ⟨_, _, _, hc, e⟩ := H α (h.transfer s); Geo.orth R ha na hc e
    have u1 := u 1
    have u2 := u (-I)
    simp only [one_mul, neg_mul, neg_re, I_mul_re, neg_neg] at u1 u2
    exact ⟨u1, u2⟩
  · rw [← e]
    refine (congrArg Multiset.sum (h v hv)).trans ?_
    rw [Multiset.sum_map_mul_right, Multiset.map_id']; rfl
end GeneralLinearForms.Descent
end
end

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RankTwoByInduction
open NumberField IsDedekindDomain Filter RamanujanSelberg TransferCuspidality
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.Descent
open scoped Classical

section
variable {F : Type} [Field F] [NumberField F] (kit : CuspidalityInputs)
include kit

/-- item 1: weakly automorphic families are automorphic -/
theorem aut_of_weak {a : Fam F} (h : IsWeaklyAutomorphic a) : Aut a := by
  have D := kit.dec F
  obtain ⟨S, r, c, hc, e⟩ := h.fam
  refine D.isoA (∑ i, c i) a ((ev_notMem S).mono fun v hv => by rw [e v hv, Finset.sum_apply]) ?_
  exact Finset.sum_induction c Aut D.add D.zero fun i _ => D.ofCusp _ (let ⟨f, hf⟩ := (hc i).1; ⟨f, (ev_notMem S).mono fun v hv => hf v hv⟩)

omit kit in
theorem unimodular_of_cuspidal (u : Main.Unramified F) {d : Fam F} (h : IsCuspidalFamily d) : ∃ S, IsUnimodularCuspidalOff S d :=
  let ⟨_, hf⟩ := h
  (exists_par_cus_of_eventually_sat (hf.mono fun v s => ⟨s, u _ v _ s⟩)).imp fun _ => And.right

theorem weak_of_aut (u : Main.Unramified F) {a : Fam F} (h : Aut a) : IsWeaklyAutomorphic a := by
  obtain ⟨l, hl, e⟩ := (kit.dec F).list a h
  refine IsWeaklyAutomorphic.congr (?_ : IsWeaklyAutomorphic l.sum) (e.mono fun _ h => h.symm)
  rw [← Fin.sum_univ_getElem l]
  exact IsWeaklyAutomorphic.sum _ _ fun i _ => (unimodular_of_cuspidal u (hl _ (List.getElem_mem i.2))).choose_spec.wa

/-- item 2: cuspidal parts of represented families are represented -/
theorem part_of_pre (u : Main.Unramified F) {R : ∀ (K : Type) [Field K] [NumberField K], Sys K → Prop} (P : Pre R) (w : ∀ α, R F α → IsWeaklyAutomorphic α)
    (d a : Fam F) (r : R F a) (h : IsCuspidalConstituent d a) : R F d := by
  obtain ⟨hd, δ, hδ, e⟩ := h
  obtain ⟨S, hS⟩ := unimodular_of_cuspidal u hd
  exact ((s_part _ P).1 F w S d hS).2 a δ r (weak_of_aut kit u hδ) e

/-- item 3: what holds for the eigenforms of rank 3 and up holds for the cuspidal families of these ranks -/
theorem big_of_forms (u : Main.Unramified F) {R : Fam F → Prop} (congr : ∀ α β : Fam F, R α → α =ᶠ[cofinite] β → R β)
    (g : ∀ n ≥ 3, ∀ f : FormsOfAllRanks.Statement.Eigenform n F, R (FormsAsCovers.Statement.params f))
    (a : Fam F) (n : ℕ) (h : IsCuspidalFamily a) (rk : Rank a n) (hn : 3 ≤ n) : R a := by
  have D := kit.dec F
  obtain ⟨f, hf⟩ := h
  obtain rfl := D.rankU a _ _ (D.rankP f a hf) rk
  obtain ⟨S, hS, -⟩ := exists_par_cus_of_eventually_sat (hf.mono fun v s => ⟨s, u f v _ s⟩)
  obtain ⟨E, e⟩ := (s_eig F).1 f S a hS
  exact congr _ _ (g _ hn (toReleaseK E)) ((ev_notMem S).mono e)

omit kit in
/-- item 4: the parameters of an eigenform are a cuspidal family -/
theorem cuspidal_params {n : ℕ} (hn : 1 ≤ n) (f : FormsOfAllRanks.Statement.Eigenform n F) : IsCuspidalFamily (FormsAsCovers.Statement.params f) :=
  let ⟨g, hg⟩ := (s_eig F).2 n hn (ofReleaseK f)
  ⟨g, (ev_notMem _).mono hg⟩
end

/-- item 5 and the plug: `core` with the transfers and the moved characters in place of the rank-two geometry -/
theorem core (t : AdelicTransferComparison.Transfers) (moved : ∀ (E : Type) [Field E] [NumberField E] [Algebra GaussianRationalField E], Nat.card Gal(E/GaussianRationalField) = 2 → MovedChars GaussianRationalField E)
    (ex : RationalInductionAndBaseChange) (geo : Descent.Geo) (pot : Potential) : Descent.Core := by
  refine ⟨Best.baseChange_of_C6 (ex GaussianRationalField).2, fun L _ _ Θ hE => ?_⟩
  have P := s_pre L Θ hE
  have aQ := s_lr ℚ (unr ℚ)
  have ir := inverseRootsImplication_holds s_lr inverseRootsTwistInduction_holds ex
  have cone := s_cone s_lim s_null
  have wQ : ∀ γ : Sys ℚ, LanglandsGroupTheory.Represents Θ γ → IsWeaklyAutomorphic γ := fun γ h => s_patch s_tr (s_cmp s_refl aQ) aQ ir (s_near aQ cone ir) _ P γ h (pot L Θ hE γ h)
  have galQ : IsGalois ℚ GaussianRationalField := @IsCyclotomicExtension.isGalois {4} ℚ GaussianRationalField _ _ _ FormsAsCovers.Close.cyclotomic
  have wK : ∀ α : Sys GaussianRationalField, LanglandsGroupTheory.Represents Θ α → IsWeaklyAutomorphic α := s_rise cone ir _ P wQ GaussianRationalField
  have high : ∀ n ≥ 3, ∀ f : FormsOfAllRanks.Statement.Eigenform n GaussianRationalField, LanglandsGroupTheory.Represents Θ (FormsAsCovers.Statement.params f) := fun n hn f => by
    refine represents_high s_rankin Θ hE (fun α h => ?_) hn f (geo n hn f)
    obtain ⟨S, r, c, hc, e⟩ := (wK α h).fam
    refine ⟨S, r, c, fun i => ⟨hc i, ((s_part _ P).1 GaussianRationalField wK S _ (hc i)).2 α (∑ j ∈ Finset.univ.erase i, c j) h
      ((was GaussianRationalField).sum _ _ _ fun j _ => (hc j).wa) (S.eventually_cofinite_notMem.mono fun v hv => ?_)⟩, e⟩
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), e v hv, Finset.sum_apply]
  have kit := CuspidalityAssembly.localIsogenyCalculus_holds
  have u := unr GaussianRationalField
  have part := part_of_pre kit u P wK
  obtain ⟨v, w, ne⟩ := exists_pair_ne (Pl GaussianRationalField)
  obtain ⟨E, _, _, _, two, -⟩ := RamanujanBound.Cusp.exists_quadratic ne
  have gal : IsGalois GaussianRationalField E := have : Algebra.IsQuadraticExtension GaussianRationalField E := ⟨two⟩; inferInstance
  obtain ⟨c1, up⟩ := ((seamedBare t).2 GaussianRationalField).2.2.2.2 E
  have all : ∀ {a : Fam GaussianRationalField}, IsCuspidalFamily a → LanglandsGroupTheory.Represents Θ a := fun {_} ha =>
    represented_of_higher kit gal two c1 up (moved E ((IsGalois.card_aut_eq_finrank _ E).trans two)) (LanglandsGroupTheory.Represents Θ)
      (fun a h => aut_of_weak kit (wK a h)) (fun a b x y => P.congr _ _ _ (x.tensor y) (.of_forall fun v => by simp [tensorSatake, CyclicBaseChange.pairs, LanglandsGroupTheory.Statement.tensor, SProd.sprod, Multiset.product, Multiset.map_bind])) (chr_holds kit galQ c1 Θ hE part) (big_of_forms kit u (fun _ _ => P.congr GaussianRationalField _ _) high) part ha
  have g : ∀ n (f : FormsOfAllRanks.Statement.Eigenform n GaussianRationalField), LanglandsGroupTheory.Represents Θ (FormsAsCovers.Statement.params f) := fun n f => by
    obtain rfl | hn := n.eq_zero_or_pos
    · obtain ⟨Z, N, Λ, -⟩ := hE.character (E := GaussianRationalField) Θ ⟨1, rfl⟩
      exact ⟨Z, N, Λ, 0, 1, .of_forall fun _ _ _ => by simp [FormsAsCovers.Statement.params]⟩
    · exact all (cuspidal_params hn f)
  refine ⟨wQ, g, fun S c hc => ⟨(s_part _ P).2 ir wQ GaussianRationalField (fun T d ⟨⟨f, hf⟩, _⟩ => all ⟨f, (ev_notMem T).mono fun v hv => hf v hv⟩) S c hc, ((s_part _ P).1 ℚ wQ S c hc).1⟩⟩

end RankTwoByInduction
