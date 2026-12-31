import GaussianModel.SteinbergRankThree.Frobenius.Radius.ConstantRelation
import GaussianModel.SteinbergRankThree.Frobenius.Lattices.Reduction
import GaussianModel.RankTwo.Foundations.SampledSystems.Product

namespace SteinbergRankThree.Frobenius.Radius
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Gauss
open scoped NNReal
noncomputable section

variable {F Ω : Lin} [Tensor F] [Tensor Ω] {k : SubField F} {U U' : Sys F} {S : Set Site}

variable (k) in
def Lifts (ξ : Galois.Point F Ω) (U : Sys F) (V : Sys Ω) : Prop := ∃ N A C, sys N A = U ∧ k N ∧ sys (ξ N) C = V ∧ ξ N ⊓ C = ξ (N ⊓ A)

namespace Lifts
variable {ξ : Galois.Point F Ω} {V V' : Sys Ω}

theorem exists_off (h : Lifts k ξ U V) (c : S.Countable) : ∃ (N A C : _) (T : Set Site), T.Countable ∧ Disjoint S T ∧ On T N ∧ On T A ∧ On T C ∧
    sys N A = U ∧ k N ∧ sys (ξ N) C = V ∧ ξ N ⊓ C = ξ (N ⊓ A) := by
  obtain ⟨N, A, C, rfl, m, rfl, e⟩ := h
  obtain ⟨T, t, n, a, y⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and (eventually_on C)))
  obtain ⟨g, d⟩ := Site.exists_disjoint t c
  exact ⟨_, _, _, _, t.image g, d, On.image n g, On.image a g, On.image y g, sys_perm .., by simpa, by simp, by simp only [← Hom.map_inf, e, ξ.map_perm]⟩

theorem mul (h : Lifts k ξ U V) (h' : Lifts k ξ U' V') : Lifts k ξ (U * U') (V * V') := by
  obtain ⟨N, A, C, S, s, -, n, a, c, rfl, m, rfl, e⟩ := h.exists_off Set.countable_empty
  obtain ⟨N', A', C', T, -, d, _, _, _, rfl, m', rfl, e'⟩ := h'.exists_off s
  have n' : On Sᶜ N' := by sites
  have a' : On Sᶜ A' := by sites
  have c' : On Sᶜ C' := by sites
  have i : ξ (N ⊓ N') = _ := ξ.map_inf_of_indep (by sites)
  refine ⟨_, _, C ⊔ C', (sys_mul n a n' a').symm, k.inf m m', by rw [i, sys_mul (ξ.on n) c (ξ.on n') c'], ?_⟩
  refine .trans ?_ (value_kernel ξ.toSpec n a n' a' (excess_value_mul₂ ξ n a n' a').ge).symm
  rw [i, ← RankTwoForms.inf_inf_sup (ξ.on n) c (ξ.on n') c', e, e', ξ.map_sup_of_indep (by sites)]

end Lifts

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} {𝒞 : 𝓕.Classes} {x : Prime W}
  {η : Valuation 𝒞 x} {B : Fibre k} {old : SitedFieldEmbedding 𝓕.Fn F} {ζ : B.Pt} (ℒ : Link η old ζ) {ι : Type} [Finite ι] {X Y : η.Metric} {γ : ℝ}

namespace Link

def point : Galois.Point F η.Ω.Res := Galois.Point.comp red ℒ.emb.toPoint

def Reps (X : η.Metric) (U : Sys F) : Prop := ∃ V, X.IsRed V ∧ Lifts k ℒ.point U V

namespace Reps
variable {ℒ}

theorem mul (h : ℒ.Reps X U) (h' : ℒ.Reps Y U') : ℒ.Reps (X * Y) (U * U') := let ⟨_, r, l⟩ := h; let ⟨_, r', l'⟩ := h'; ⟨_, r.mul r', l.mul l'⟩

theorem pow (h : ℒ.Reps X U) : ∀ n : ℕ, ℒ.Reps (X ^ n) (U ^ n)
  | 0 => ⟨1, .one, ⊤, ⊥, ⊥, rfl, k.top, by simp [Sys.one_def], by simp⟩
  | n + 1 => (h.pow n).mul h

end Reps
end Link
end
end SteinbergRankThree.Frobenius.Radius
