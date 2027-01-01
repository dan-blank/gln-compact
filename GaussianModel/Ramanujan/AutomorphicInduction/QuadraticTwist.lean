import Functoriality.Statements.AutomorphicForms.BaseChangeCuspidality.GaloisConjugate
import Functoriality.Statements.NumberFields.Places.Fibres
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.CuspFormComparison
import GaussianModel.Ramanujan.Automorphic.Main
import GaussianModel.Ramanujan.GramIntersectionMatrix.Main
import GaussianModel.Ramanujan.BaseChange.Main
-- The Ramanujan bound in every rank without the rank-two geometry, from two hypotheses: the transfers (gln: from `heads`) and `CharExists`.
-- Classical sources: Arthur-Clozel (automorphic induction, cuspidality criterion), Mackey.
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RankTwoByInduction
open NumberField IsDedekindDomain Filter RamanujanSelberg TransferCuspidality MeasureTheory
open TransferCuspidality.LocalUnitEmbedding TransferCuspidality.UnitaryCharacterForms
open scoped Classical Pointwise

/-- The bound at `v` for one form. -/
def BoundAt {F : Type} [Field F] [NumberField F] (v : Pl F) (f : Form F) : Prop := ∀ a, Sat v f.φ a → ∀ z ∈ a, ‖z‖ = 1

/-- `ψ` is unramified at `w` with value `c` on uniformisers. -/
def ValueAt {E : Type} [Field E] [NumberField E] (ψ : (Ad E)ˣ →* ℂˣ) (w : Pl E) (c : ℂ) : Prop :=
  (∀ y : (w.adicCompletionIntegers E)ˣ, ψ (iv w (Units.map (w.adicCompletionIntegers E).subtype.toMonoidHom y)) = 1) ∧ ∀ ϖ, Unif w ϖ → (ψ (iv w ϖ) : ℂ) = c

/-- A quadratic `E/F` with one unramified place `w` above `v`, and for each `n` a unitary Hecke character, unramified at `w`, whose `n`-th power is not its own conjugate. -/
def CharExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F), ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (w : Pl E),
  IsGalois F E ∧ Module.finrank F E = 2 ∧ (∀ w' : Pl E, w'.under (𝓞 F) = v ↔ w' = w) ∧ w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 F) ≠ 0 ∧
  ∀ n : ℕ, 0 < n → ∃ (ψ : (Ad E)ˣ →* ℂˣ) (c : Pl E → ℂ), IsUnitaryHeckeCharacter ψ ∧ ValueAt ψ w (c w) ∧ ‖c w‖ = 1 ∧ (∀ᶠ u in cofinite, ValueAt ψ u (c u)) ∧
    ∀ σ : Gal(E/F), σ ≠ 1 → ¬ ∀ᶠ u : Pl E in cofinite, ∀ u' : Pl E, u'.asIdeal = σ • u.asIdeal → c u' ^ n = c u ^ n

section twist
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

/-- A form with Satake numbers almost everywhere has a twist that is not its own conjugate. -/
theorem exists_twist (two : Nat.card Gal(E/F) = 2) {w : Pl E} {h : Form E} {b : Fam E} (hb : Par h b)
    (ch : ∃ (ψ : (Ad E)ˣ →* ℂˣ) (c : Pl E → ℂ), IsUnitaryHeckeCharacter ψ ∧ ValueAt ψ w (c w) ∧ ‖c w‖ = 1 ∧ (∀ᶠ u in cofinite, ValueAt ψ u (c u)) ∧
      ∀ σ : Gal(E/F), σ ≠ 1 → ¬ ∀ᶠ u : Pl E in cofinite, ∀ u' : Pl E, u'.asIdeal = σ • u.asIdeal → c u' ^ h.n = c u ^ h.n) :
    ∃ (h' : Form E) (b' : Fam E) (c : ℂ), h'.n = h.n ∧ Par h' b' ∧ (∀ σ : Gal(E/F), σ ≠ 1 → ¬ IsGaloisConjugate σ b' b') ∧
      ‖c‖ = 1 ∧ ∀ a, Sat w h.φ a → Sat w h'.φ (a.map (c * ·)) := by
  by_cases self : ∀ σ : Gal(E/F), σ ≠ 1 → ¬ IsGaloisConjugate σ b b
  · exact ⟨h, b, 1, rfl, hb, self, by simp, fun a ha => by simpa using ha⟩
  push Not at self
  obtain ⟨σ, hσ, conj⟩ := self
  obtain ⟨ψ, c, unit, at_w, one, ae, ne⟩ := ch
  refine ⟨⟨h.n, h.pos, tf h.φ ψ, isCuspForm_twist unit h.cusp⟩, tw c b, c w, rfl, ?_, fun τ hτ conj' => ne τ hτ ?_, one, fun a ha => satake_twist₃ w ha at_w.1 at_w.2⟩
  · filter_upwards [hb, ae] with u s t using satake_twist₃ u s t.1 t.2
  obtain rfl : τ = σ := ((Nat.card_eq_two_iff' (1 : Gal(E/F))).1 two).unique hτ hσ
  have nz := ((CuspidalityAssembly.localIsogenyCalculus_holds.ops E).2.2 b ⟨h, hb⟩).2.2.2
  filter_upwards [conj, conj', hb, nz] with u p p' s z u' hu
  have e := congrArg Multiset.prod (p' u' hu)
  have card : (b u).card = h.n := s.1
  have key (m : Multiset ℂ) (x : ℂ) : (m.map (x * ·)).prod = x ^ m.card * m.prod :=
    Multiset.induction_on m (by simp) fun a m h => by rw [Multiset.map_cons, Multiset.prod_cons, h, Multiset.card_cons, Multiset.prod_cons]; ring
  simp only [tw, p u' hu, key, card] at e
  exact mul_right_cancel₀ (Multiset.prod_ne_zero z.1) e
end twist

theorem bound_of_induced (kit : CuspidalityInputs) (adj : AdjunctionInExtensions) {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (c1 : C1 F E) (gal : IsGalois F E) {v : Pl F} (ram : ∀ w : Pl E, w.under (𝓞 F) = v → w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 F) ≠ 0)
    {h : Form E} {b : Fam E} (hb : Par h b) (free : ∀ σ : Gal(E/F), σ ≠ 1 → ¬ IsGaloisConjugate σ b b)
    (big : ∀ g : Form F, g.n = h.n * Module.finrank F E → BoundAt v g)
    (a : Pl E → Multiset ℂ) (ha : ∀ w : Pl E, w.under (𝓞 F) = v → Sat w h.φ (a w)) {w : Pl E} (hw : w.under (𝓞 F) = v) {y : ℂ} (hy : y ∈ a w) : ‖y‖ = 1 := by
  obtain ⟨S, rank, unitary, sat, -⟩ := c1 h
  have cusp : IsCuspidalFamily b := ⟨h, hb⟩
  have aut : Aut (automorphicInductionSatake F b) := (adj F E).ai c1 b ((kit.dec E).ofCusp b cusp)
  have good : ∀ᶠ v' : Pl F in cofinite, S.HasIsobaricSatakeParameters v' (automorphicInductionSatake F b v') := by
    filter_upwards [PlacesOfExtension.unrEv (F := F) (K := E), PlacesOfExtension.downEv (F := F) (K := E) _ hb] with v' u p
    exact sat v' b fun w hw => ⟨u w hw, p w hw⟩
  have single : IsCuspidalFamily (automorphicInductionSatake F b) := ((critA kit adj F E b cusp aut).2 gal).2 free
  obtain ⟨g, gn, gs, -⟩ := kit.exa F S _ good single
  have at_v := gs v _ (sat v a fun w hw => ⟨(ram w hw).1, ha w hw⟩)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq y (Nat.pos_of_ne_zero (ram w hw).2)
  have mem : r ∈ ∑ᶠ w ∈ {w : Pl E | w.under (𝓞 F) = v}, (a w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 F))) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (PlacesOfExtension.fibFinite v), Multiset.mem_sum]
    exact ⟨w, by simpa using hw, Multiset.mem_bind.2 ⟨y, hy, (Polynomial.mem_nthRoots (Nat.pos_of_ne_zero (ram w hw).2)).2 hr⟩⟩
  rw [← hr, norm_pow, big g (gn.trans rank) _ at_v r mem, one_pow]

section compare
open RamanujanBound.Statement GeneralLinearForms GeneralLinearForms.Main.Top GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Arcs.LocalZetaIntegralTheory
variable {E : Type} [Field E] [NumberField E] {n : ℕ} {v : Pl E}

/-- A cusp form of `RamanujanBound` with central character is one of `RamanujanSelberg`. -/
theorem cusp_to {φ : G E n → ℂ} (h : RamanujanBound.Statement.IsCuspForm φ) (z : HasCentralCharacter φ) : RamanujanSelberg.IsCuspForm φ := by
  have := s_Ra_adelesLocallyCompact E
  have hf := (Grand.Cusp.isCuspForm_iff.1 h).2
  refine (adelicAnalysis_cusp_holds E n φ).2 hf.1 ⟨fun γ g _ => hf.3 γ g, fun i hi hin g => ?_⟩ (fun z' => ?_) hf.2 h.ne_zero
  · borelize (LanglandsGroupStatements.Cls E)
    have : CompactSpace (LanglandsGroupStatements.Cls E) := LanglandsGroupStatements.compact_cls
    let μ : Measure (Fin n → Fin n → LanglandsGroupStatements.Cls E) := Measure.addHaar
    have e1 := h.5 μ i hi hin g
    simp only [Main.SatakeParameterComparison.unipotent_eq] at e1
    have e := (LanglandsGroupStatements.integral_const_term hf.1 hf.2 hf.3 μ i g).symm.trans e1
    exact (smul_eq_zero.1 e).resolve_left measureReal_univ_ne_zero
  · obtain ⟨ω, hω⟩ := z
    refine ⟨_, fun g => Eq.trans ?_ (hω z' g)⟩
    congr 2
    refine Units.ext ?_
    show Matrix.diagonal _ = Matrix.scalar _ _
    rw [Matrix.scalar_apply]; congr 1; funext a; simp

/-- Same Satake numbers at `v`, and Satake numbers almost everywhere. -/
theorem exists_form (pos : 0 < n) {φ : G E n → ℂ} {α : Fin n → ℂ} (h : RamanujanBound.Statement.IsCuspForm φ) (s : HasSatake v φ α) :
    ∃ f : Form E, f.n = n ∧ Sat v f.φ (Finset.univ.val.map α) ∧ ∃ b, Par f b := by
  obtain ⟨ψ, c, s, z, ae⟩ := RamanujanBound.Cusp.exists_central h s
  choose! β hβ using fun u (hu : ∃ β, HasSatake u ψ β) => hu
  exact ⟨⟨n, pos, ψ, cusp_to c z⟩, rfl, sat_of s, fun u => Finset.univ.val.map (β u), ae.mono fun u hu => sat_of (hβ u hu)⟩

theorem cusp_from (f : Form E) : RamanujanBound.Statement.IsCuspForm f.φ := Main.SatakeParameterComparison.isCuspForm s_Ra_adelesLocallyCompact
  adelic_analysis_box_statement adelic_analysis_strong_approximation adelicAnalysis_average_holds adelicAnalysis_cusp_holds f.cusp

theorem exists_param (f : Form E) {a : Multiset ℂ} (h : Sat v f.φ a) : ∃ α : Fin f.n → ℂ, a = Finset.univ.val.map α := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep a
  have hl : l.length = f.n := h.1
  refine ⟨fun i => l.get (i.cast hl.symm), ?_⟩
  rw [Fin.univ_val_map, ← List.ofFn_congr hl, List.ofFn_get]; rfl

theorem boundAt_of (f : Form E) (H : ∀ α : Fin f.n → ℂ, HasSatake v f.φ α → ∀ i, ‖α i‖ = 1) : BoundAt v f := fun a h z hz => by
  obtain ⟨α, rfl⟩ := exists_param f h
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
  exact H α (Main.SatakeParameterComparison.hasSatake h) i

theorem one (f : Form E) (l : f.n ≤ 1) : BoundAt v f := boundAt_of f fun α s => RamanujanBound.Cusp.ramanujan_of_le_one l E v f.φ α (cusp_from f) s

theorem big (f : Form E) (l : 3 ≤ f.n) (np : ¬ v.asIdeal.absNorm.Prime) : BoundAt v f :=
  boundAt_of f fun α s => RamanujanBound.Cusp.beyond_of_three_le l E v f.φ α (cusp_from f) s np

/-- The same numbers at `v` on a form with Satake numbers almost everywhere. -/
theorem exists_good (f : Form E) {a : Multiset ℂ} (h : Sat v f.φ a) : ∃ g : Form E, g.n = f.n ∧ Sat v g.φ a ∧ ∃ b, Par g b := by
  obtain ⟨α, rfl⟩ := exists_param f h
  exact exists_form f.pos (cusp_from f) (Main.SatakeParameterComparison.hasSatake h)
end compare

/-- Every rank at every place of non-prime norm. -/
theorem beyond_two (trans : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E], C1 F E ∧ BaseChangeExists F E) (chars : CharExists)
    (F : Type) [Field F] [NumberField F] (v : Pl F) (np : ¬ (Ideal.absNorm v.asIdeal).Prime) (f : Form F) : BoundAt v f := fun a hf z hz => by
  obtain ⟨E, _, _, _, w, gal, two, only, ram, deg, ch⟩ := chars F v
  have hw := (only w).2 rfl
  have card : Nat.card Gal(E/F) = 2 := (IsGalois.card_aut_eq_finrank F E).trans two
  obtain ⟨S, -, unitary, sat, -⟩ := (trans F E).2 f
  obtain ⟨p, hp, e⟩ := sat w a (hw.symm ▸ hf)
  have : z ^ w.asIdeal.inertiaDeg (𝓞 F) ∈ a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)) := Multiset.mem_map_of_mem _ hz
  rw [e, Multiset.mem_sum] at this
  obtain ⟨i, -, hi⟩ := this
  obtain ⟨y, hy, ey⟩ := Multiset.mem_map.1 hi
  have y1 : ‖y‖ = 1 := by
    rcases Nat.lt_or_ge (S.f i).n 2 with lt | ge
    · exact one _ (by omega) _ (hp i) y hy
    obtain ⟨g, gn, gs, b, hb⟩ := exists_good (S.f i) (hp i)
    obtain ⟨h', b', c, n, hb', free, c1, loc⟩ := exists_twist card hb (ch g.n g.pos)
    have := bound_of_induced CuspidalityAssembly.localIsogenyCalculus_holds CuspidalityAssembly.adjAll (trans F E).1 gal
      (fun w' hw' => by obtain rfl := (only w').1 hw'; exact ⟨ram, deg⟩) hb' free (fun g' gn' => big g' (by rw [gn', n, gn, two]; omega) np)
      (fun _ => (p i).map (c * ·)) (fun w' hw' => by obtain rfl := (only w').1 hw'; exact loc _ gs) hw (Multiset.mem_map_of_mem _ hy)
    rwa [norm_mul, c1, one_mul] at this
  rw [unitary i] at ey
  have : ‖z‖ ^ w.asIdeal.inertiaDeg (𝓞 F) = 1 := by rw [← norm_pow, ← ey]; simpa using y1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) deg).1 this

/-- Fact A: what `RamanujanBound.Main.ramanujan` states, in every rank and at every place. -/
theorem ramanujan (trans : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E], C1 F E ∧ BaseChangeExists F E) (chars : CharExists)
    (n : ℕ) : RamanujanBound.Statement.Ramanujan n := by
  refine RamanujanBound.Change.ramanujan (fun m E _ _ v φ α c s np i => ?_) n
  obtain ⟨f, -, sat, -⟩ := exists_form i.pos c s
  exact beyond_two trans chars E v np f _ sat _ (Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))

end RankTwoByInduction
