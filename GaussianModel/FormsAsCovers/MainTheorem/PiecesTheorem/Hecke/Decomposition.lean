import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.LegVanishing
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.PiecewisePolynomialClass
import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.ChartNets

noncomputable section
namespace FormsAsCovers.Summit.Hecke
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Hecke FormsAsCovers.Tests.Cusp Space Sheaves Filter Finset Fibres NumberField
open Grand (Chain HasField Fld frank)
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (Pair IsGauss step band)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True (IsFamily)
open FormsAsCovers.Infinity.True.Finite (on)
variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {Ω : Set P} {Z U : P → ℝ} {S : Ω → ℝ} {t : Rule Ω} {Φ Ψ : Operator P}

variable (d Z Φ) in
def IsClass : Prop := ∃ c : Class Z, ∀ᶠ T in theories P d, ∀ ⦃a χ⦄, T.IsTest (T.LiesOn Z) a χ → c.Gives T χ (Φ T χ)

variable (d Z U Φ) in
def VanishesFarAlongLeg : Prop := IsClass d Z Φ ∧ ∀ᶠ r : ℝ in atTop, ∀ᶠ T in theories P d, ∀ ⦃a χ⦄, T.IsTest (T.LiesOn Z) a χ →
  ∀ M, T.LiesOn Z M → T.LiesOn (U - r • Z) M → Φ T χ M = 0

theorem IsClass.comp : IsClass d Z Φ → IsClass d Z Ψ → IsLocal Z d Ψ → IsClass d Z fun T χ => Φ T (Ψ T χ) := fun ⟨c, h⟩ ⟨c', k⟩ l =>
  ⟨c.mul c', by filter_upwards [h, k, l.bound] with T h k ⟨_, b⟩ _ _ t using (h (b t)).mul (k t)⟩

theorem VanishesFarAlongLeg.comp (h : VanishesFarAlongLeg d Z U Φ) (k : IsClass d Z Ψ) (l : IsLocal Z d Ψ) : VanishesFarAlongLeg d Z U fun T χ => Φ T (Ψ T χ) :=
  ⟨h.1.comp k l, h.2.mono fun _ h => by filter_upwards [h, l.bound] with T h ⟨_, b⟩ _ _ t using h (b t)⟩

variable (d Ω Z) in
def lifts : Submodule ℝ (Operator P × Rule Ω) where
  carrier := {x | ∀ᶠ I in inner Ω Z d, ∀ ⦃a χ⦄, I.S.IsTest (I.S.LiesOn Z) a χ → ∀ M, x.1 I.S χ (I.ι M) = x.2 I.T (χ ∘ I.ι) M}
  zero_mem' := Eventually.of_forall (f := inner Ω Z d) fun _ _ _ _ _ => rfl
  add_mem' a b := (Eventually.and (f := inner Ω Z d) a b).mono fun _ h _ _ t M => congrArg₂ (· + ·) (h.1 t M) (h.2 t M)
  smul_mem' r _ a := Eventually.mono (f := inner Ω Z d) a fun _ h _ _ t M => congrArg (r * ·) (h t M)

theorem mem_lifts : (Φ, t) ∈ lifts d Ω Z ↔ ∀ᶠ I in inner Ω Z d, ∀ ⦃a χ⦄, I.S.IsTest (I.S.LiesOn Z) a χ → ∀ M, Φ I.S χ (I.ι M) = t I.T (χ ∘ I.ι) M := .rfl

section
variable (node : IsNode Ω Z) (e : on Ω Z = S) (pw : t ∈ piecewise (space Ω) S S)
include node e pw

variable (d) in
theorem exists_lift : ∃ Φ, (Φ, t) ∈ lifts d Ω Z := by
  subst e
  obtain ⟨c, h⟩ := exists_class (d := d) node pw
  refine ⟨fun T χ => Classical.epsilon (c.Gives T χ), mem_lifts.2 ?_⟩
  filter_upwards [h, inner_whole (eventually_theories_of_rich (c.unique node.div))] with I h u _ _ k M
  exact (u (Classical.epsilon_spec ⟨_, h k⟩) (h k) _ (I.forall_iff.1 (fun _ => id) M)).trans (I.extend_apply ..)

theorem isClass_of_lift (l : (Φ, t) ∈ lifts d Ω Z) : IsClass d Z Φ := by
  subst e
  refine (exists_class (d := d) node pw).imp fun c h => node.of_inner ?_
  filter_upwards [h, mem_lifts.1 l] with I h l _ χ k
  have e := (I.forall_iff (p := fun M => Φ I.S χ M = I.extend (t I.T (χ ∘ I.ι)) M)).2 fun M => (l k M).trans (I.extend_apply ..).symm
  exact ⟨fun _ _ _ x a b c => by rw [e _ a, e _ b, e _ c]; exact (h k).1 x a b c, fun x M m => (e M (on_left M m)).trans ((h k).2 x M m)⟩

theorem vanishingSubmodule_of_lift (l : (Φ, t) ∈ lifts d Ω Z) {V F : Ω → ℝ} (div : V ∈ (space Ω).Div)
    (zero : ∀ᶠ T in (space Ω).rich, T.HasAngles S → ∀ a χ, T.IsTest (T.LiesOn S) a χ → ∀ M, T.LiesOn (S ⊓ F) M → t T χ M = 0)
    (le : ∀ᶠ r : ℝ in atTop, Within S (V - r • S) F) : VanishesFarAlongLeg d Z (up V) Φ := by
  refine ⟨isClass_of_lift node e pw l, le.mono fun r le => node.of_inner ?_⟩
  subst e
  have dF := sub_mem (up_div V) ((whole P).Div.smul_mem r node.div)
  filter_upwards [eventually_inner_of_rich zero, mem_lifts.1 l, inner_liesOn dF, eventually_inner_of_rich (eventually_inf (on_div node.div) (on_div dF))] with I zero l lies inf _ χ k
  refine I.forall_iff.2 fun M m => (l k M).trans (zero I.angles _ _ (I.isTest_iff.2 k) M (le.liesOn M ?_))
  simpa only [map_sub, on_up div, map_smul] using inf M (I.liesOn M) ((lies M).2 m)

end

variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [IsGauss (Fld n)] {pr : P → Pair n} (G : Good n N) {f : Lattices n N → ℝ} {σ ε : ℝ}

variable (pr f) in
def combination : Operator P := ∑ j : Fin (frank n + 1), G.coeff j • fun T => Fibres.test pr T (hecke G.v j f) (special pr G.v)

def guide : Option ℝ → Chain (Graph.base n) → ℝ
  | none, c => c.fieldAnomaly G.b
  | some σ, c => (1 + (Real.exp (σ - step G.v / 2))⁻¹) * band c (link (step G.v) σ)

variable (pr) in
abbrev guideOn (x : Option ℝ) : sharp pr → ℝ := fun p => guide G x (pr p).det

set_option linter.unusedSectionVars false

theorem guide_none : guideOn pr G none = G.Z _ fun p => (pr p).chain := funext fun p => (pr p).first _

theorem isSmall_trim (w : IsShort f σ) (p : 0 < ε) (j : ℕ) : IsSmall (hecke G.v j (trim f ε)) (σ + j * Real.log G.v.asIdeal.absNorm) :=
  ⟨(w.1.trim p.le).hecke j G.not_mem, Good.spot_hecke G.not_mem fun o => w.2 fun z => o (by simp [trim, z, p.le]), w.1.compact j G.not_mem p⟩

variable (h : IsFamily pr) (rank : 2 ≤ frank n)
include h rank

theorem isClass_test (w : IsSmall f σ) : IsClass d (special pr G.v) fun T => Fibres.test pr T f (special pr G.v) :=
  have s := isSpecial h rank G.not_mem
  let ⟨K, fine, _⟩ := exists_fine (N := N) s.fibre.1 (.of_forall fun _ => trivial)
  isClass_of_lift s.1 rfl (fine.piecewise s.fibre w) (mem_lifts.2 (s.inner_charts K ⟨w.1, w.2⟩))

end FormsAsCovers.Summit.Hecke
