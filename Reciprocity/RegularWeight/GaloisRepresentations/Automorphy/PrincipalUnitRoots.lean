import Mathlib
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Statements
import Reciprocity.RegularWeight.Statements.EndStatements.Nonvacuity
import Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.InducedIrreducible
import Reciprocity.RegularWeight.Assembly.Reciprocity.TotallyRealCharacters
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
section
open Polynomial
noncomputable section
namespace RegularReciprocity.PrincipalUnitRoots₂
variable {p : ℕ} [Fact p.Prime]

theorem lt_one_iff (x : ℤ_[p]) : ‖x‖ < 1 ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

theorem norm_of_res_ne {x : ℤ_[p]} (h : PadicInt.toZMod x ≠ 0) : ‖x‖ = 1 :=
  le_antisymm x.norm_le_one (not_lt.1 fun h' => h ((lt_one_iff x).1 h'))

theorem res_k : ((p + 1 : ℕ) : ZMod p) = 1 := by simp

theorem norm_k : ‖((p + 1 : ℕ) : ℤ_[p])‖ = 1 :=
  norm_of_res_ne (by rw [map_natCast, res_k]; exact one_ne_zero)

theorem norm_pow_sub {z w : ℤ_[p]} (hz : PadicInt.toZMod z = 1) (hw : PadicInt.toZMod w = 1) :
    ‖z ^ (p + 1) - w ^ (p + 1)‖ = ‖z - w‖ := by
  rw [← geom_sum₂_mul, norm_mul]
  have : PadicInt.toZMod (∑ i ∈ Finset.range (p + 1), z ^ i * w ^ (p + 1 - 1 - i)) = 1 := by
    simp [map_sum, hz, hw]
  rw [norm_of_res_ne (by rw [this]; exact one_ne_zero), one_mul]

theorem exists_root {u : ℤ_[p]} (hu : PadicInt.toZMod u = 1) :
    ∃ z : ℤ_[p], PadicInt.toZMod z = 1 ∧ z ^ (p + 1) = u := by
  have hd : (X ^ (p + 1) - C u : ℤ_[p][X]).derivative.aeval (1 : ℤ_[p]) = ((p + 1 : ℕ) : ℤ_[p]) := by
    simp
  have hn : ‖(X ^ (p + 1) - C u : ℤ_[p][X]).aeval (1 : ℤ_[p])‖ <
      ‖(X ^ (p + 1) - C u : ℤ_[p][X]).derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
    rw [hd, norm_k, one_pow, lt_one_iff]
    simp [hu]
  obtain ⟨z, hz, hz1, -, -⟩ := hensels_lemma hn
  rw [hd, norm_k, lt_one_iff, map_sub, map_one, sub_eq_zero] at hz1
  refine ⟨z, hz1, ?_⟩
  simpa [sub_eq_zero] using hz

theorem root_unique {z w : ℤ_[p]} (hz : PadicInt.toZMod z = 1) (hw : PadicInt.toZMod w = 1)
    (h : z ^ (p + 1) = w ^ (p + 1)) : z = w := by
  have := norm_pow_sub hz hw
  rw [h, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at this
  exact this

end RegularReciprocity.PrincipalUnitRoots₂
end
end
section
noncomputable section
namespace RegularReciprocity.PrincipalUnitRoots₂
open PadicHodge
variable {p : ℕ} [Fact p.Prime]

def cy (g : Γ p) : ℤ_[p] := (cyclotomicCharacter (Qp p) p g.toRingEquiv).val
theorem cyclotomic_character_mul (g h : Γ p) : cy (g * h) = cy g * cy h := by
  rw [cy, cy, cy, ← Units.val_mul, ← map_mul]; rfl
theorem continuous_cy₂ : Continuous (cy (p := p)) :=
  Units.continuous_val.comp (cyclotomicCharacter.continuous p ℚ_[p] (Qp p))

def uu (g : Γ p) : ℤ_[p] := cy g ^ (p - 1)
theorem toZMod_uu_eq_one (g : Γ p) : PadicInt.toZMod (uu g) = 1 := by
  have hu : IsUnit (cy g) := (cyclotomicCharacter (Qp p) p g.toRingEquiv).isUnit
  have h0 : PadicInt.toZMod (cy g) ≠ 0 := (hu.map PadicInt.toZMod).ne_zero
  rw [uu, map_pow]
  exact ZMod.pow_card_sub_one_eq_one h0

def principalUnitRoot (u : {u : ℤ_[p] // PadicInt.toZMod u = 1}) : ℤ_[p] := (exists_root u.2).choose
theorem principalUnitRoot_spec (u : {u : ℤ_[p] // PadicInt.toZMod u = 1}) :
    PadicInt.toZMod (principalUnitRoot u) = 1 ∧ principalUnitRoot u ^ (p + 1) = u.1 := (exists_root u.2).choose_spec
theorem isometry_principalUnitRoot : Isometry (principalUnitRoot (p := p)) := Isometry.of_dist_eq fun u v => by
  rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm, ← norm_pow_sub (principalUnitRoot_spec u).1 (principalUnitRoot_spec v).1,
    (principalUnitRoot_spec u).2, (principalUnitRoot_spec v).2]

def ps (g : Γ p) : ℤ_[p] := principalUnitRoot ⟨uu g, toZMod_uu_eq_one g⟩
theorem ps_res (g : Γ p) : PadicInt.toZMod (ps g) = 1 := (principalUnitRoot_spec _).1
theorem ps_pow (g : Γ p) : ps g ^ (p + 1) = cy g ^ (p - 1) := (principalUnitRoot_spec _).2
theorem ps_mul (g h : Γ p) : ps (g * h) = ps g * ps h := by
  refine root_unique (ps_res _) (by rw [map_mul, ps_res, ps_res, one_mul]) ?_
  rw [mul_pow, ps_pow, ps_pow, ps_pow, cyclotomic_character_mul, mul_pow]
theorem ps_cont : Continuous (ps (p := p)) :=
  isometry_principalUnitRoot.continuous.comp (continuous_induced_rng.2 (continuous_cy₂.pow _))
theorem ps_unit (g : Γ p) : IsUnit (ps g) :=
  PadicInt.isUnit_iff.2 (norm_of_res_ne (by rw [ps_res]; exact one_ne_zero))

def psL (g : Γ p) : (Qp p)ˣ := Units.map (algebraMap ℤ_[p] (Qp p)).toMonoidHom (ps_unit g).unit
theorem psL_val (g : Γ p) : (psL g : Qp p) = algebraMap ℤ_[p] (Qp p) (ps g) := rfl
theorem psL_mul (g h : Γ p) : psL (g * h) = psL g * psL h := Units.ext (by simp [psL_val, ps_mul])
theorem continuous_psL : Continuous fun g : Γ p => (psL g : Qp p) := by
  have h2 : Continuous (algebraMap ℤ_[p] (Qp p)) := by
    have : (algebraMap ℤ_[p] (Qp p) : ℤ_[p] → Qp p) = (algebraMap ℚ_[p] (Qp p)) ∘ (fun a : ℤ_[p] => (a : ℚ_[p])) :=
      funext fun a => IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p) a
    rw [this]
    exact (continuous_algebraMap ℚ_[p] (Qp p)).comp continuous_subtype_val
  exact h2.comp ps_cont

def rho : LRep p 1 := dgL fun _ => psL
theorem rho_val (g : Γ p) : (rho g).val = Matrix.diagonal fun _ => (psL g : Qp p) := rfl
theorem rho_rep : IsRepL ⊤ (rho (p := p)) := by
  refine ⟨isOpen_univ, fun a _ b _ => Units.ext ?_, ?_⟩
  · rw [Units.val_mul, rho_val, rho_val, rho_val, Matrix.diagonal_mul_diagonal, psL_mul, Units.val_mul]
  · refine Continuous.continuousOn ?_
    simp only [rho_val]
    exact continuous_pi fun i => continuous_pi fun j => by
      simp only [Matrix.diagonal_apply]
      split_ifs
      · exact continuous_psL
      · exact continuous_const

end RegularReciprocity.PrincipalUnitRoots₂
end
end
section
noncomputable section
namespace RegularReciprocity.PrincipalUnitRoots₂
open PadicHodge
variable {p : ℕ} [Fact p.Prime]

def pw (j : ℕ) : LRep p 1 := dgL fun _ g => psL g ^ j
theorem character_power_val (j : ℕ) (g : Γ p) : (pw j g).val = Matrix.diagonal fun _ => ((psL g ^ j : (Qp p)ˣ) : Qp p) := rfl
theorem character_power_zero : pw 0 = (1 : LRep p 1) := funext fun g => Units.ext (by
  rw [character_power_val]; simp)
theorem pw_succ_eq_kronecker (j : ℕ) (g : Γ p) : (pw (j + 1) g).val =
    Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kroneckerMap (· * ·) (pw j g).val (rho g).val) := by
  ext i k
  fin_cases i; fin_cases k
  simp [character_power_val, rho_val, Matrix.kroneckerMap_apply, pow_succ]

theorem one_rep : IsRepL ⊤ (1 : LRep p 1) :=
  ⟨isOpen_univ, fun _ _ _ _ => by simp, continuousOn_const⟩

theorem of_isHodgeTateLocal_rho (hL : T.HodgeTateDeRhamProperties p) {a : ℤ} (hr : IsHodgeTateLocal ⊤ (rho (p := p))) (ha : HasHT ⊤ (rho (p := p)) 1 {a}) (j : ℕ) :
    IsHodgeTateLocal ⊤ (pw (p := p) j) ∧ HasHT ⊤ (pw (p := p) j) 1 {(j : ℤ) * a} := by
  induction j with
  | zero =>
    rw [character_power_zero]
    have h := (hL.triv 1 ⊤ isOpen_univ).2
    refine ⟨⟨one_rep, fun γ => ⟨_, by simp, h γ⟩⟩, ?_⟩
    simpa using h 1
  | succ j ih =>
    have t := (hL.tens 1 1 ⊤ (pw j) rho (pw (j + 1)) fun g _ => pw_succ_eq_kronecker j g).2.2 ih.1 hr
    refine ⟨t.1, ?_⟩
    have := t.2 1 _ _ ih.2 ha
    simpa [add_mul, add_comm] using this

theorem character_power_top (g : Γ p) : (pw (p := p) (p + 1) g).val =
    ((epsL g ^ (((p - 1 : ℕ)) : ℤ) : (Qp p)ˣ) : Qp p) • ((1 : LRep p 1) g).val := by
  rw [character_power_val]
  ext i k
  fin_cases i; fin_cases k
  simp only [Units.val_pow_eq_pow_val, psL_val, ← map_pow, ps_pow, zpow_natCast]
  simp [map_pow]
  rfl

theorem not_deRham_rho (hL : T.HodgeTateDeRhamProperties p) : ¬ DeR ⊤ (rho (p := p)) := by
  intro hd
  have hr := hL.hodgeTateOfDeRham 1 ⊤ rho hd
  obtain ⟨M, hM, hh⟩ := hr.2 1
  obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 hM
  have h1 := (of_isHodgeTateLocal_rho hL hr hh (p + 1)).2
  have tw := (hL.twist 1 ⊤ 1 (pw (p + 1)) ((p - 1 : ℕ) : ℤ) fun g _ => character_power_top g).2.2.2
  have h0 := (hL.triv 1 ⊤ isOpen_univ).2 1
  have e := h1 (((p + 1 : ℕ) : ℤ) * a)
  rw [tw, ← h0, Multiset.count_singleton_self] at e
  simp only [Multiset.replicate_one, Multiset.count_singleton] at e
  split_ifs at e with hx
  have hp := (Fact.out : p.Prime).two_le
  have hx' : ((p : ℤ) + 1) * a + ((p : ℤ) - 1) = 0 := by push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at hx; linarith
  rcases le_or_gt 0 a with h | h <;> nlinarith

end RegularReciprocity.PrincipalUnitRoots₂
end
end
section
open DworkFamily.St
namespace RegularReciprocity.ReciprocityAssembly₂

theorem notAllDeR : St.ExistsNonDeRhamCharacter := fun p _ =>
  ⟨PrincipalUnitRoots₂.rho, PrincipalUnitRoots₂.rho_rep, PrincipalUnitRoots₂.not_deRham_rho (PadicHodge.local_admissibility_laws p)⟩

end RegularReciprocity.ReciprocityAssembly₂

end
