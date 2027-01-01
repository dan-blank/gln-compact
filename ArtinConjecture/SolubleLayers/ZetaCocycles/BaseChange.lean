import ArtinConjecture.SolubleLayers.ZetaCocycles.Form
import ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.OpenSubgroups

namespace ArtinSoluble.Z

open Polynomial Pointwise

section
variable {k : Type} [Field k]

theorem ofRoots_cons (α : k) (a : Multiset k) : ofRoots (α ::ₘ a) = (1 - C α * X) * ofRoots a := by simp [ofRoots]

theorem ofRoots_ne_zero (a : Multiset k) : ofRoots a ≠ 0 := fun h => by
  simpa [ofRoots, eval_multiset_prod] using congrArg (eval 0) h

theorem ofRoots_pow (a : Multiset k) {f : ℕ} (hf : f ≠ 0) :
    ofRoots (a.map (· ^ f)) = ofRoots ((ofRoots a).roots.map (·⁻¹ ^ f)) := by
  induction a using Multiset.induction with
  | empty => simp [ofRoots]
  | cons α a ih =>
    by_cases h : α = 0
    · simpa [ofRoots_cons, h, hf] using ih
    have : (1 - C α * X).roots = {α⁻¹} := by rw [← roots_neg, neg_sub]; simpa using roots_C_mul_X_sub_C 1 h
    rw [ofRoots_cons, roots_mul (ofRoots_cons α a ▸ ofRoots_ne_zero _), this]
    simp [ofRoots_cons, ih]

theorem ofRoots_pow_congr {a b : Multiset k} (h : ofRoots a = ofRoots b) {f : ℕ} (hf : f ≠ 0) :
    ofRoots (a.map (· ^ f)) = ofRoots (b.map (· ^ f)) := by rw [ofRoots_pow a hf, ofRoots_pow b hf, h]
end

theorem resDeg_dvd {G G₁ : Subgroup GQ} (h : G₁ ≤ G) (v : QPlace) : resDeg G v ∣ resDeg G₁ v :=
  Subgroup.relIndex_dvd_of_le_left _ (by gcongr)

namespace Form

variable {π π₁ π₂ : Form}

theorem isOpen (π : Form) : IsOpen (π.G : Set GQ) := by
  have : FiniteDimensional ℚ π.K := inferInstance
  exact @IntermediateField.fixingSubgroup_isOpen _ _ _ _ _ π.K (by convert this)

theorem resDeg_ne_zero (π : Form) (v : QPlace) : resDeg π.G v ≠ 0 := by
  have := π.G.quotient_finite_of_isOpen π.isOpen
  have : π.G.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ne_zero_of_dvd_ne_zero ?_ (Subgroup.relIndex_dvd_of_le_left _ le_sup_left)
  rw [Subgroup.inf_relIndex_left]; exact Subgroup.FiniteIndex.index_ne_zero

theorem IsBC.deg_ne_zero (h : π.IsBC π₁) (v) : resDeg π₁.G v / resDeg π.G v ≠ 0 :=
  (Nat.div_ne_zero_iff_of_dvd (resDeg_dvd h.le v)).2 ⟨π₁.resDeg_ne_zero v, π.resDeg_ne_zero v⟩

theorem IsBC.of_le (h₁ : π.IsBC π₁) (h₂ : π.IsBC π₂) (h : π₂.G ≤ π₁.G) : π₁.IsBC π₂ := by
  refine ⟨h, ?_⟩
  filter_upwards [h₁.frob, h₂.frob] with v ⟨a, ha, ea⟩ ⟨b, hb, eb⟩
  refine ⟨_, ea, ?_⟩
  rw [eb, ofRoots_pow_congr (hb.symm.trans ha) (h₂.deg_ne_zero v), Multiset.map_map]
  simp only [Function.comp_def, ← pow_mul', Nat.div_mul_div (resDeg_dvd h v) (resDeg_dvd h₁.le v)]

end Form

end ArtinSoluble.Z
