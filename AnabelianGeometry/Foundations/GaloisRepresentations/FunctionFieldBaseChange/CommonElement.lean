import AnabelianGeometry.Foundations.Statements.PurityGLn.PureRoots
import AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.CharpolyRootsInverse
import AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.AutomorphismDegree
import AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
import AnabelianGeometry.Foundations.LFunctions.RankinSelberg.InverseTwist
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear.CommonElement
open HE HR FunctionFieldLanglands FunctionFieldLanglands.LocalSystemEquidistribution.RealPushforwardRoots
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {l : ℕ} [Fact l.Prime] {r : ℕ}
def ActsAsPowerOnRootsOfUnity (a : ℕ) (g : GK K) : Prop := ∀ x : Cl K, IsOfFinOrder x → g x = x ^ a
theorem per {F : Type} [Field F] (p a : ℕ) [Fact p.Prime] [CharP F p] {x : F} (h : IsOfFinOrder x) : ∃ M, 1 ≤ M ∧ x ^ (p ^ a) ^ M = x := by
  obtain ⟨i, j, hij, e⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => x ^ (p ^ a) ^ n) (fun n => Submonoid.pow_mem _ (Submonoid.mem_powers x) _) h.finite_powers
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
  refine ⟨k + 1, by omega, iterateFrobenius_inj F p (a * i) ?_⟩
  simp only [iterateFrobenius_def]
  rw [pow_mul p, e, ← pow_mul, ← pow_add]; congr 2; omega
theorem card (ka : Type) [Field ka] [Finite ka] (p : ℕ) [CharP ka p] : ∃ f, 1 ≤ f ∧ Nat.card ka = p ^ f := by
  have := Fintype.ofFinite ka
  obtain ⟨a, -, ha⟩ := FiniteField.card ka p
  exact ⟨a, a.2, Nat.card_eq_fintype_card.trans ha⟩
theorem frob_iff [Finite ka] (hK : B.IsFunField ka K) {p f : ℕ} (hf : 1 ≤ f) (hq : Nat.card ka = p ^ f) (V : P ka K) {s} (hs : below s = V.1) (g : GK K) :
    FrobAt g s ↔ Fr p g s (f * V.deg) := by
  have h2 : Nat.card (IsLocalRing.ResidueField (below s)) = p ^ (f * V.deg) := by
    rw [hs, pow_mul, ← hq]; exact ((FunctionFieldLFunctionRoots.base_holds ka K hK).2.2.2.2.2.2.1 V).2
  rw [FrobAt, h2]
  exact ⟨fun h => ⟨Nat.mul_pos hf (B2.one_le_place_degree ‹_› hK V), h⟩, fun h => h.2⟩
theorem actsAsPowerOnRootsOfUnity_of_frobAt [Finite ka] (hK : B.IsFunField ka K) (V : P ka K) {s} (hs : below s = V.1) {g : GK K} (h : FrobAt g s) : ActsAsPowerOnRootsOfUnity (Nat.card ka ^ V.deg) g := by
  obtain ⟨p, hp⟩ := CharP.exists ka
  have := Fact.mk (CharP.char_is_prime ka p)
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K _).injective p
  obtain ⟨f, h1, h2⟩ := card ka p
  intro x hx
  obtain ⟨M, a, b⟩ := per p 1 hx
  rw [h2, ← pow_mul]
  exact AutomorphismDegreeMod.fr_apply p ((frob_iff hK h1 h2 V hs g).1 h) a (by simpa using b)
theorem roots_charpoly_smul_eq_map (M : GL (Fin r) (LadicAlgebraicClosure₂ l)) {c : LadicAlgebraicClosure₂ l} (hc : c ≠ 0) : (c • M.val).charpoly.roots = M.val.charpoly.roots.map (c * ·) := by
  refine roots_of ⟨c • M.val, c⁻¹ • M⁻¹.val, by simp [smul_smul, hc], by simp [smul_smul, hc]⟩ _ (by simpa [hc] using nz M) fun n _ => ?_
  simp only [Units.val_pow_eq_pow_val, _root_.smul_pow, Matrix.trace_smul, tr_pow, Multiset.map_map, Function.comp_def, mul_pow, Multiset.sum_map_mul_left, smul_eq_mul]
end PadicSections.G.PurityGeneralLinear.CommonElement
