import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.LocalToGlobal

noncomputable section
namespace ProPGrothendieck.SO.V
open MulAction Subgroup Topology Filter Function
open scoped Classical
variable {p n : ℕ} {B M : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [AddCommGroup M] {ρ : Representation ℤ B M} (F : Subgroup B)
abbrev Sc := {y : B ⧸ F → B // ∀ q, (y q : B ⧸ F) = q}
instance : MulAction B (Sc F) where
  smul b y := ⟨fun q => b * y.1 (b⁻¹ • q), fun q => (congrArg (b • ·) (y.2 (b⁻¹ • q))).trans (smul_inv_smul b q)⟩
  one_smul y := Subtype.ext (funext fun q => show 1 * y.1 (1⁻¹ • q) = _ by simp)
  mul_smul a b y := Subtype.ext (funext fun q => show a * b * y.1 ((a * b)⁻¹ • q) = a * (b * y.1 (b⁻¹ • a⁻¹ • q)) by simp [mul_smul, mul_assoc])
variable {F}
theorem continuous_apply_inv_smul [DiscreteTopology (B ⧸ F)] {X A : Type} [TopologicalSpace X] [TopologicalSpace A] {b : X → B} {y : X → B ⧸ F → A} (cb : Continuous b) (cy : Continuous y) (q) : Continuous fun x => y x ((b x)⁻¹ • q) :=
  (continuous_prod_of_discrete_left.2 fun q => continuous_apply q : Continuous fun a : (B ⧸ F) × (B ⧸ F → A) => a.2 a.1).comp ((cb.inv.smul continuous_const).prodMk cy)
instance [DiscreteTopology (B ⧸ F)] : ContinuousSMul B (Sc F) := ⟨(continuous_pi fun q => continuous_fst.mul (continuous_apply_inv_smul continuous_fst (continuous_subtype_val.comp continuous_snd) q)).subtype_mk _⟩
def rt (q : B ⧸ F) (u : F) (y : Sc F) : Sc F := ⟨update y.1 q (y.1 q * u), fun r => by
  by_cases h : r = q
  · rw [h, update_self, QuotientGroup.mk_mul_of_mem _ u.2, y.2]
  · rw [update_of_ne h, y.2]⟩
theorem continuous_rightTranslate₂ (q : B ⧸ F) : Continuous fun a : F × Sc F => rt q a.1 a.2 :=
  continuous_induced_rng.2 ((continuous_subtype_val.comp continuous_snd).update q (((continuous_apply q).comp (continuous_subtype_val.comp continuous_snd)).mul (continuous_subtype_val.comp continuous_fst)))
section
omit [TopologicalSpace B] [IsTopologicalGroup B]
theorem rightTranslate_mul₈ (q : B ⧸ F) (u v : F) (y) : rt q (u * v) y = rt q v (rt q u y) := Subtype.ext (by simp [rt, mul_assoc])
theorem rightTranslate_one₁₄ (q : B ⧸ F) (y) : rt q 1 y = y := Subtype.ext (by simp [rt])
theorem rightTranslate_comm₂ {q r : B ⧸ F} (h : q ≠ r) (u v : F) (y) : rt q u (rt r v y) = rt r v (rt q u y) := Subtype.ext (by simp [rt, h, h.symm, update_comm h])
end
variable (M) in
def rr (q : B ⧸ F) : Representation ℤ F (LocallyConstant (Sc F) M) where
  toFun u := LocallyConstant.comapₗ ℤ ⟨rt q u, (continuous_rightTranslate₂ q).comp (continuous_const.prodMk continuous_id)⟩
  map_one' := by ext f y; exact congrArg f (rightTranslate_one₁₄ q y)
  map_mul' u v := by ext f y; exact congrArg f (rightTranslate_mul₈ q u v y)
variable (x : Fin n → F)
def ee (q : B ⧸ F) (j : Option (Fin n)) : Module.End ℤ (LocallyConstant (Sc F) M) := j.elim 1 fun j => rr M q (x j) - 1
theorem rr_commute_of_ne {q r : B ⧸ F} (h : q ≠ r) (u v : F) : Commute (rr M q u) (rr M r v) := by ext f y; exact congrArg f (rightTranslate_comm₂ h u v y).symm
theorem cosetOperator_commute_action {q r : B ⧸ F} (h : q ≠ r) (j) (v : F) : Commute (ee (M := M) x q j) (rr M r v) := by cases j; exacts [.one_left _, (rr_commute_of_ne h _ _).sub_left (.one_left _)]
theorem cosetOperator_commute_cosetOperator {q r : B ⧸ F} (h : q ≠ r) (i j) : Commute (ee (M := M) x q i) (ee (M := M) x r j) := by cases j; exacts [.one_right _, (cosetOperator_commute_action x h _ _).sub_right (.one_right _)]
variable [Fintype (B ⧸ F)]
def dd (a : B ⧸ F → Option (Fin n)) : Module.End ℤ (LocallyConstant (Sc F) M) := Finset.univ.noncommProd (fun q => ee (M := M) x q (a q)) fun _ _ _ _ h => cosetOperator_commute_cosetOperator x h _ _
def sz (a : B ⧸ F → Option (Fin n)) : ℕ := (Finset.univ.filter (a · ≠ none)).card
variable [CompactSpace (Sc F)] (de : Dense (Subgroup.closure (Set.range x) : Set F)) (tM : ∀ f : LocallyConstant (Sc F) M, ∃ k, p ^ k • f = 0)
  (fz : ∀ τ : Representation ℤ F (LocallyConstant (Sc F) M), IsSmoothPrimaryTorsion p τ → ∀ a, ∃ d, Z1 ⊤ τ d ∧ d ∘ x = a)
include de tM fz
end ProPGrothendieck.SO.V
